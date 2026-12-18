import Tidal.Echo.Resolution
import Tidal.Echo.Station

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal
open Crossover (Base size size_pos size_le log_size_pos same_Q First)
open Watch (time)

variable {E : Set ℝ} {f : ℝ → ℝ}

open Letter (Logbook)

theorem Uniform.clocks (h : Uniform E f) (A C : ℝ) {g τ : ℝ} (hg : 0 < g) (hτ : 0 < τ) :
    ∃ L > 0, ∀ᶠ q in fine E,
      ∀ z ∈ ({f q.1,f q.2} : Set ℝ), ∀ b : Logbook A C z, b.start.G ≤ g →
        ∀ i ∈ Icc (index f q) (index f q+1), |b.clock τ i-scale q| ≤ L*log (scale q) := by
  obtain ⟨B,hB,hb⟩ := h.resolution
  obtain ⟨M,hM,hm⟩ := h.regular.increment
  let D := Letter.error A C (Duration.B C g) M τ
  have hD : 0 < D := Letter.error_pos (by unfold Duration.B; positivity) A C M τ
  let L := 2*D+3*M+2*B
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [different,h.logs,late.eventually (Selection.log_dominated 1 (2*L))]
    with q he hl ht z hz b hg' i hi
  let n := index f q
  have hu := h.distinct q.1.2 q.2.2 he
  have hx := mem_image_of_mem f q.1.2
  have hy := mem_image_of_mem f q.2.2
  have ha := same_Q (diverge (h.regular.point _ hx) (h.regular.point _ hy) hu).1
  have hv : z ∈ f '' E ∧ time z n = time (f q.1) n := by
    rcases mem_insert_iff.mp hz with rfl|hr
    · exact ⟨hx,rfl⟩
    rw [mem_singleton_iff.mp hr]
    exact ⟨hy,congrArg (fun t => 2*log t) ha.symm⟩
  have lim (k : ℕ) (hk : k ≤ n+1) : log (size k) ≤ 2*log (scale q) :=
    (log_le_log (size_pos _) (by unfold size; gcongr)).trans hl.2
  have hv' : |scale q-time z n| ≤ B*log (size n) := by
    rw [hv.2]
    exact (hb _ q.1.2 _ q.2.2 he).1
  have hd : |(b.proper τ).era i-time z i| ≤ D*log (size i) :=
    b.proper_close τ hM (hm z hv.1) hg' i
  have hj : n ≤ i ∧ i ≤ n+1 := hi
  have hw : time z i - time z n ≤ 3*M*log (scale q) := by
    have hh := hm z hv.1 n (i-n)
    rw [Nat.add_sub_of_le hj.1] at hh
    have hu' : ((i-n:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show i-n ≤ 1 by omega)
    have hl' := mul_le_mul_of_nonneg_left (show ((i-n:ℕ):ℝ)+log (size n) ≤ 3*log (scale q)
      by linarith only [hu',lim n (by omega),hl.1]) hM
    unfold time
    linarith only [hh,hl']
  have hi' : time z n ≤ time z i := by
    unfold time
    exact mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono _ hj.1)) (by norm_num)
  have he' : |(b.proper τ).era i-scale q| ≤ L*log (scale q) := by
    have hq := mul_nonneg hM (zero_le_one.trans hl.1)
    unfold L
    rw [abs_le]
    constructor <;> linarith only [hw,hi',hq,(abs_le.mp hd).1,(abs_le.mp hd).2,
      (abs_le.mp hv').1,(abs_le.mp hv').2,mul_le_mul_of_nonneg_left (lim i hj.2) hD.le,
      mul_le_mul_of_nonneg_left (lim n (by omega)) hB.le]
  have ht' : 0 < (b.proper τ).era i := by
    rw [pow_one] at ht
    linarith only [ht,(abs_le.mp he').1,mul_pos hL (one_pos.trans_le hl.1)]
  rwa [b.exact_time hτ i ht']

open Letter

variable {A C : ℝ} {q : E × E}

theorem Uniform.detect (h : Uniform E f) :
    ∃ B > 0, ∀ q : E × E, q.1 ≠ q.2 → ∀ x y,
      ∀ b : Logbook A C (f q.1), ∀ e : Logbook A C (f q.2),
      ∀ d g w, Station g b x w d → ∀ v, Station g e y v d →
      ∀ (a : Axes b) (d : Axes e) (j k : ℕ → Scan.Cut),
        let D := Scan.lengths (a.signal g) j
        let L := Scan.lengths (d.signal g) k
        IsLeast {i | D i ≠ L i} (index f q) ∧ firstLength D L = index f q ∧
        (b.continuants (index f q)).1 = (e.continuants (index f q)).1 ∧
        |scale q - 2*log (b.continuants (index f q)).1| ≤ B*log (size (index f q)) := by
  obtain ⟨B,hB,hb⟩ := h.resolution
  refine ⟨B,hB,fun q he x y b e _ g w hw v hv a d j k => ?_⟩
  have hi : (q.1:ℝ) ≠ q.2 := fun h => he (Subtype.ext h)
  have hx := h.regular.point _ (mem_image_of_mem f q.1.2)
  have hy := h.regular.point _ (mem_image_of_mem f q.2.2)
  have ht := diverge hx hy (h.distinct q.1.2 q.2.2 hi)
  dsimp only
  rw [(hw.scan a j).2,(hv.scan d k).2,b.Q_eq hx,e.Q_eq hy]
  refine ⟨⟨ht.2,fun i he => le_of_not_gt fun hi => he ?_⟩,rfl,same_Q ht.1,
    (hb _ q.1.2 _ q.2.2 hi).1⟩
  rw [← hx.nat_digit,← hy.nat_digit,ht.1 i hi]

end
end Tidal.Echo
