import Tidal.BandFlux.Avoid

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def near (c d : ℝ) := Ioo (c-d) (c+d) ∩ Icc (0:ℝ) 1

theorem cost {c d : ℝ} (hd : 0 ≤ d) :
    weight (near c d) ≤ ENNReal.ofReal (2*d*min 1 (c+d)) := by
  unfold weight
  refine (setLIntegral_mono
    (measurable_const (a := ENNReal.ofReal (min 1 (c+d))))
    (fun r hr => ENNReal.ofReal_le_ofReal (le_min hr.2.2 hr.1.2.le))).trans ?_
  rw [setLIntegral_const,mul_comm,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*d)]
  exact mul_le_mul_left (measure_mono (inter_subset_left :
    near c d ⊆ Ioo (c-d) (c+d)) |>.trans_eq (by
      rw [Real.volume_Ioo,show c+d-(c-d) = 2*d by ring])) _

/-- Arbitrary prescribed targets may move from band to band.
At the zero end the exceptional cost is quadratic in the radius. -/
theorem moving (A : ℝ) (c d : ℕ → ℝ) (hc : ∀ b, 0 ≤ c b) (hd : ∀ b, 0 ≤ d b)
    (h : Summable fun b : ℕ => (b:ℝ)^3 * (2*d b*min 1 (c b+d b))) :
    ∀ᵐ v ∂volume, 0 < v 2 → ∀ᶠ b : ℕ in atTop,
      dates A (2^b) (near (c b) (d b)) v = ∅ := by
  refine avoid A (fun _ => measurableSet_Ioo.inter measurableSet_Icc) ?_
  unfold Light
  have he (b : ℕ) : 0 ≤ (b:ℝ)^3 * (2*d b*min 1 (c b+d b)) := by
    have := hc b
    have := hd b
    positivity
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal (∑' b : ℕ, (b:ℝ)^3 * (2*d b*min 1 (c b+d b)))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg he h]
  apply ENNReal.tsum_le_tsum
  intro b
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (b:ℝ)^3)]
  exact mul_le_mul_right (cost (hd b)) _

theorem excluded (A : ℝ) (c : ℕ → ℝ) (hc : ∀ b, 0 ≤ c b) :
    ∀ᵐ v ∂volume, 0 < v 2 → ∀ᶠ b : ℕ in atTop,
      dates A (2^b) (near (c b) (1/(b:ℝ)^5)) v = ∅ := by
  apply moving A c _ hc (fun _ => by positivity)
  refine Summable.of_nonneg_of_le ?_ ?_
    ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2)
  · intro b
    have := hc b
    positivity
  intro b
  by_cases hb : b = 0
  · simp [hb]
  have hp : 0 < (b:ℝ) := by positivity
  refine le_trans (b := (b:ℝ)^3*(2*(1/(b:ℝ)^5)*1)) (by gcongr; exact min_le_left ..) ?_
  simp only [mul_one]
  field_simp
  exact le_rfl

end
end Tidal.BandFlux
