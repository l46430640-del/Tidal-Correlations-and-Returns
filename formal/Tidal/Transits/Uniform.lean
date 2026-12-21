import Tidal.Transits.Travel
import Tidal.Transits.Bound
import Tidal.Panorama.Accuracy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage Surge Panorama

theorem journeys (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, Travel a i γ δ := by
  filter_upwards [Transits.moving a h.away,Transits.moving a h.speed,Transits.moving a h.continuous] with i hs hv hc
  exact ⟨h.margin,hs,fun t ht => (hc t ht).continuousWithinAt,fun t ht _ _ hu => hv t ht _ hu⟩

theorem calibrate (he : Estimate a i x) :
    |integral (Q a i)-integral (parameter x)| ≤ 60*err a i := by
  rw [← parameter_eq,abs_sub_comm]
  exact (log_lip he.large (Passage.one a i)).trans (by linarith only [he.reciprocal])

/-- Cross-calibration also works when the estimate is taken at a
different point of the same sweep, with no genericity assumption. -/
theorem uniform (a : Train) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ : ℝ → ℝ, Travel a i γ δ →
      (∃ t, Peak a i t (γ t) ∧ ∀ u ∈ zone a i, axial a.o (γ u) u = 0 ↔ u = t) ∧
      ∀ x, Estimate a i x →
        |Passage.measured a i γ-integral (parameter x)| ≤ (92+52/δ)*exp (-width a i) := by
  have hs := (small_limit a).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [bands a,uniformly a hd,hs.eventually_lt_const hd,Transits.control a hd]
    with i hi hp hb hc γ h
  refine ⟨h.zero hi hb hp,fun x he => ?_⟩
  have ht := hi.wide
  have hl : err a i ≤ exp (-width a i) := by
    rw [err,Surge.small,pow_two,← exp_add,exp_le_exp]
    linarith only [ht]
  have hu := (loss hi hd).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [ht] : -2*width a i ≤ -width a i))
    (by norm_num)) hd.le)
  refine (abs_sub_le _ (integral (Q a i)) _).trans ?_
  have h₁ := hc γ h
  unfold lip at h₁
  rw [add_mul,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv] at h₁ hu ⊢
  linarith only [h₁,calibrate he,hl,hu]

end
end Tidal.Transits
