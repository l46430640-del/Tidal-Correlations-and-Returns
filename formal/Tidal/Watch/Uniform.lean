import Tidal.Watch.Blocks
import Tidal.Crossover.Joint

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Uniform control on a countable cover modulo null sets. Selecting
density points after this restriction keeps almost every base, not
just one subset of positive length. -/

variable {E : Set ℝ} {z : ℝ → ℝ} {K L : ℝ}

theorem restrict (f : Fiber E z K) {A : Set ℝ} (ha : A ⊆ E) (hm : MeasurableSet A) :
    Fiber A z K :=
  ⟨hm,f.map.mono_measure (Measure.restrict_mono_set _ ha),fun _ h => f.image _ (ha h),
    f.constant,fun _ h _ h' => f.lower _ (ha h) _ (ha h')⟩

structure Shared (x : ℝ) (Y : ℝ → ℝ) (D : Set ℝ) : Prop extends Track x Y D where
  control : ∃ S, Regular S ∧ x ∈ S ∧ ∀ ε ∈ D, Y ε ∈ S

theorem paired (f : Fiber E z K) (hz : Measurable z)
    (hu : ∀ l ∈ E, ∀ l' ∈ E, |z l-z l'| ≤ L*|l-l'|)
    {P : Pair → Prop} (hp : ∀ᵐ p ∂area, P p) :
    ∀ᵐ l ∂volume.restrict E, l ∈ E ∧ ∃ D, MeasurableSet D ∧
      (∀ ε ∈ D, l+ε ∈ E ∧ P (z l,z (l+ε))) ∧ Shared (z l) (fun ε => z (l+ε)) D := by
  obtain ⟨S,hm,hr,ha⟩ := cover
  let A := fun i => E ∩ z ⁻¹' S i
  have hf (i : ℕ) : Fiber (A i) z K := restrict f inter_subset_left (f.domain.inter (hz (hm i)))
  have ht (i : ℕ) := (ae_restrict_iff' (hf i).domain).mp
    (tracks (hf i) (fun _ h _ h' => hu _ h.1 _ h'.1) hp)
  filter_upwards [ae_restrict_mem f.domain,f.pull ha,
    ae_restrict_of_ae (ae_all_iff.mpr ht)] with l hl hs h
  obtain ⟨i,hi⟩ := hs
  obtain ⟨_,D,hD,he,hg⟩ := h i ⟨hl,hi⟩
  exact ⟨hl,D,hD,fun _ h' => ⟨(he _ h').1.1,(he _ h').2⟩,hg,S i,hr i,hi,
    fun _ h' => (he _ h').1.2⟩

variable {x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {S : Set ℝ}

theorem Shared.first_time (ht : Shared x Y D) :
    ∃ K ≥ 0, ∀ᶠ ε in 𝓝[D] 0, ∀ z ∈ ({x,Y ε} : Set ℝ),
      |time z (gap x (Y ε))-m ε| ≤ K*log (m ε) := by
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  obtain ⟨C,hC,hc⟩ := hr.increment
  obtain ⟨B,hB,hb⟩ := ht.locate
  have hle := nhdsWithin_mono 0 ht.positive
  refine ⟨20+C*(2*B+3),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.common,hb,ht.base.scale.filter_mono hle,
    ht.base.logs.filter_mono hle] with ε hε he hg hs hl z hz
  let k := depth x ε
  let g := gap x (Y ε)
  have hn : k ≤ g := hg.1.1
  have heq : z ∈ S ∧ Q z k = Q x k := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,rfl⟩
    exact ⟨hy _ hε,(same_Q he.1).symm⟩
  have h1 := hc z heq.1 k (g-k)
  have h2 := log_le_log (Q_pos _ _) (Q_mono z hn)
  rw [Nat.add_sub_of_le hn,heq.2] at h1
  rw [heq.2] at h2
  have h3 : (↑(g-k):ℝ) ≤ span B k :=
    Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr hg.1.2)
  have h4 : (↑(g-k):ℝ)+log (size k) ≤ (2*B+3)*log (m ε) := by
    linarith only [(span_bounds hB.le k).2,h3,hl.1,hl.2,mul_le_mul_of_nonneg_left hl.2 hB.le]
  have h5 := mul_le_mul_of_nonneg_left h4 hC
  have h6 : 0 ≤ C*((2*B+3)*log (m ε)) := by
    have : 0 < log (m ε) := one_pos.trans_le hl.1
    positivity
  change |2*log (Q z g)-m ε| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h5,h6,hs.clock.1,hs.clock.2,hl.1,hl.2,log_size_pos k]

theorem Shared.at_first (ht : Shared x Y D) {F : ℝ → ℝ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ᶠ n in atTop, ∀ ε ∈ D, ∀ z ∈ ({x,Y ε} : Set ℝ),
      |F ε z n-time z n| ≤ C*log (size n)) :
    ∃ K ≥ 0, ∀ᶠ ε in 𝓝[D] 0, ∀ z ∈ ({x,Y ε} : Set ℝ),
      |F ε z (gap x (Y ε))-m ε| ≤ K*log (m ε) := by
  obtain ⟨K,hK,hf⟩ := ht.first_time
  have hle := nhdsWithin_mono 0 ht.positive
  have hg : Tendsto (fun ε => gap x (Y ε)) (𝓝[D] 0) atTop := by
    obtain ⟨B,_,hb⟩ := ht.locate
    exact tendsto_atTop_mono' _ (hb.mono fun _ h => h.1.1) ((depth_top x).mono_left hle)
  refine ⟨K+3*C,by positivity,?_⟩
  filter_upwards [hg.eventually hc,hf,self_mem_nhdsWithin,
    ht.lifetime.eventually_le_const (show (1:ℝ)<2 by norm_num),
    m_top.eventually (eventually_ge_atTop (2/h+1)) |>.filter_mono hle,
    m_top.eventually (eventually_ge_atTop 2) |>.filter_mono hle] with ε he hk hε hr hu hm z hz
  have hp : 0 < m ε := by linarith
  rw [horizon,div_le_iff₀ (div_pos hp hpos),← mul_div_assoc,← div_mul_eq_mul_div] at hr
  have h1 : size (gap x (Y ε)) ≤ (m ε)^2 := by unfold size; nlinarith
  have h2 := log_le_log (size_pos _) h1
  rw [log_pow] at h2
  push_cast at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  have h4 : 0 ≤ log (m ε) := log_nonneg (by linarith)
  refine (abs_sub_le _ (time z (gap x (Y ε))) _).trans ?_
  linarith only [he _ hε _ hz,hk _ hz,h3,mul_nonneg hC h4]

end
end Tidal.Watch
