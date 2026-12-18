import Tidal.Assembly.Chosen

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (price Starts freeze price_le)
open Spelling (peak)
open Cluster (budget)

variable {δ d C σ c b ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ}
  {R w j : ℕ} {p : ℕ → ℝ}

/-- Failure at a prescribed launch, even keeping every display and
even knowing the amplitude. The western launch can depend on the base. -/
def FixedLoss (N : Assembly δ d C σ u S) (R w : ℕ) (c ρ : ℝ) :=
  ∀ b : ℝ, ∀ p : ℕ → ℝ, (∀ᶠ a in atTop, p a ≤ price c b a) →
    ∀ (P : Recorder R p) (t : Rider (Data.second d)),
      ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ r : Rider (Data.first d), ∃ᶠ y in 𝓝[>] (0:ℝ),
        ENNReal.ofReal (ρ*y) ≤ volume (Ioo 0 y ∩ N.lostAt P w ⟨l,hl⟩ r t)

theorem Aligned.fixedLoss (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) (hR : 1 < R) (ho : N.Forced R w c ρ) :
    N.FixedLoss R w c ρ := by
  intro b p hp P t
  choose D hD h₀ using h.still hm t R p
  let Q (J : ℕ) (s z : Starts R p J) :=
    rewind (u 0) C (Data.margin d) (budget c (offset b)) P s z
  have h₁ (J : ℕ) (s z : Starts R p J) := ho (offset b) (Q J s z) (D J) (hD J)
  filter_upwards [ae_all_iff.mpr h₀,(Watch.restrict hf.fiber hs hm).pull
    (freeze hR (u 0) C hd),ae_all_iff.mpr (fun J => ae_all_iff.mpr fun s =>
      ae_all_iff.mpr (h₁ J s)),ae_restrict_mem hm] with l he hx hy hl
  let a : S := ⟨l,hl⟩
  obtain ⟨J,hJ⟩ := hx p (by
    filter_upwards [hp,price_le c b] with n hn ht using hn.trans ht)
  refine ⟨hl,fun r => ?_⟩
  obtain ⟨_,h₃⟩ := hy J (opening (N.west a r) R p J) (opening (N.east a t) R p J)
  obtain ⟨T,hT,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.chosen (l := a) hR hJ hp P w r t)
  apply (h₃.and_eventually ((eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds)).mono
  rintro y ⟨hy,hb⟩
  refine hy.trans (measure_mono ?_)
  rintro ε ⟨⟨hε,h₂⟩,hw⟩
  exact ⟨hε,hv ⟨hε.1,hε.2.trans hb⟩ hw (he J hl ε h₂ hw.1)⟩

theorem FixedLoss.mono {α : ℝ} (h : N.FixedLoss R w c ρ) (ha : α ≤ ρ) :
    N.FixedLoss R w c α := by
  intro b p hp P t
  filter_upwards [h b p hp P t] with l hl
  obtain ⟨hl,hh⟩ := hl
  refine ⟨hl,fun r => ((hh r).and_eventually self_mem_nhdsWithin).mono fun y he => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha
    (show 0 < y from he.2).le)).trans he.1

def Recorded (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ (w : ℕ) (c : ℝ),
    (c ≤ 2*((w:ℝ)+1) → ∀ ρ ∈ Ioo (0:ℝ) (1/2), N.FixedLoss R w c ρ) ∧
    ∀ j : ℕ, c ≤ 2*((w:ℝ)+j+1) → N.FixedLoss R w c (249/500*peak j)

theorem Aligned.recorded (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) (hl : N.Obstruction) (he : N.ExactLoss) :
    N.Recorded := fun _ hR _ _ =>
  ⟨fun hc _ hρ => h.fixedLoss hd hm hs hf hR (hl.forced hm hR hc hρ),
    fun _ hc => h.fixedLoss hd hm hs hf hR (he.forced hm hR hc)⟩

theorem Recorded.measured (h : N.Recorded) {f : ℕ → Bool} (hf : FromBits f)
    (hR : 1 < R) (hj : 0 < j) (hc : c ≤ 2*((w:ℝ)+j+1)) :
    ∃ F > (0:ℝ), Tendsto (Spelling.sample f j) atTop (𝓝 F) ∧ N.FixedLoss R w c (2/5*F) :=
  ⟨_,Spelling.stationary_pos j,hf.1.1 j,
    ((h R hR w c).2 j hc).mono (by linarith only [(Spelling.density hj).2,Spelling.peak_pos j])⟩

end
end Tidal.Letter.Assembly
