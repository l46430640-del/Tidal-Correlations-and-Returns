import Tidal.Fresh.Stopping
import Tidal.Resolution.Records

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

variable {V : ℕ → Set ℝ} {δ L r : ℝ}
variable {E D : Set ℝ} {f : ℝ → ℝ} {l K : ℝ}

def fails (E : Set ℝ) (f : ℝ → ℝ) (l : ℝ) (V : ℕ → Set ℝ) :=
  {ε : ℝ | l+ε ∈ E ∧
    let n := splitAt (f l) (f (l+ε))
    gaussMap^[n+3] (f (l+ε)) ∈ V n}

theorem volume_bound (hf : Fiber E f K)
    (hn : ∀ ε > 0, l+ε ∈ E → Near L (f l) (f (l+ε)) ε)
    (hv : ∀ n, MeasurableSet (V n))
    (hc : ∀ w : Stops (f l) L r, phase (V w.val.1) ≤ ENNReal.ofReal δ)
    (hd : 0 ≤ δ) :
    volume (Ioo 0 r ∩ fails E f l V) ≤ ENNReal.ofReal (20/3*K*L*δ*r) := by
  let U := sweep (f l) L r V
  have hm := measurable_sweep (f l) L r hv
  have hs : Ioo 0 r ∩ fails E f l V ⊆ (fun ε => l+ε) ⁻¹' (f ⁻¹' U ∩ E) :=
    fun _ h => ⟨cover (hn _ h.1.1 h.2.1) h.1.2 h.2.2,h.2.1⟩
  apply (measure_mono hs).trans
  rw [measure_preimage_add,← Measure.restrict_apply' hf.domain,
    ← Measure.map_apply_of_aemeasurable hf.map hm]
  refine (hf.domination _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right (sweep_bound hv hc) _).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hf.constant]
  congr 1
  ring

/-- Arbitrary tests of the second tail may depend on the entire first
record. Vanishing probability suffices, without summability. -/
theorem transfer (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) (hl : l ∈ E)
    (hm : MeasurableSet D) (hd : RightFull D) (hv : ∀ n, MeasurableSet (V n))
    (ho : ∀ δ > 0, ∀ᶠ n in atTop, phase (V n) ≤ ENNReal.ofReal δ) :
    ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧
      ∀ ε ∈ U, l+ε ∈ E →
        let n := splitAt (f l) (f (l+ε))
        gaussMap^[n+3] (f (l+ε)) ∉ V n := by
  obtain ⟨L,hL,hn⟩ := Streak.comparison h
  obtain ⟨K,hk⟩ := Resolution.fiber h he hf
  let T := toMeasurable volume (fails E f l V)
  refine ⟨D \ T,sdiff_subset,hm.diff (measurableSet_toMeasurable ..),right_remove hd ?_,
    fun _ hε he' hm' => hε.2 (subset_toMeasurable _ _ ⟨he',hm'⟩)⟩
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hl' := one_pos.trans_le hL
  have hh := hk.constant
  let δ := η/(20/3*K*L+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ho δ hδ)
  filter_upwards [self_mem_nhdsWithin, late (f l) hL N] with r hr ha
  have hr' : 0 < r := hr
  have hh' : 20/3*K*L*δ < η := by
    have h₁ : δ*(20/3*K*L+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [h₁,hδ]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),inter_comm,
    Measure.measure_toMeasurable_inter_of_sFinite measurableSet_Ioo,inter_comm,
    div_lt_iff₀ hr']
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (volume_bound hk (hn _ hl) hv (fun w => hN _ (ha w)) hδ.le)) ?_
  exact mul_lt_mul_of_pos_right hh' hr'

end
end Tidal.Fresh
