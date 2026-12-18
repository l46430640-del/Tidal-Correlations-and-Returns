import Tidal.Cluster.Size
import Tidal.Grid.Boundary

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {A : ℝ} {R s H : ℕ}

private theorem border (ha : 1 ≤ A) (H a : ℕ) :
    gaussMeasure (gaussMap^[a] ⁻¹' Grid.edge A (128*(1/2:ℝ)^H)) ≤
      ENNReal.ofReal (133120*A*(1/2:ℝ)^H) := by
  let u := 128*(1/2:ℝ)^H
  have hu : 0 < u := by unfold u; positivity
  refine (Grid.boundary (zero_lt_one.trans_le ha) hu.le a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h : 2*A*(1+u)+2 ≤ 260*A := by
    have h₁ : u ≤ 128 := mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [ha,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans ha)]
  have h₁ := mul_le_mul_of_nonneg_right h hu.le
  unfold u at *
  linarith only [h₁]

def danger (R s H : ℕ) :=
  ⋃ a ∈ Finset.range (endAt s H+1), gaussMap^[a] ⁻¹' Grid.edge (grid R s H) (128*(1/2:ℝ)^H)

private theorem cost (hR : 1 < R) (s : ℕ) :
    ∀ᶠ H in atTop, gaussMeasure (danger R s H) ≤
      ENNReal.ofReal ((133120*(4*s+7:ℝ))*((H:ℝ)^((4*s+6)*5)*(1/2:ℝ)^H)) := by
  filter_upwards [room hR s,iter_top.eventually (eventually_ge_atTop 1)] with H hr hl
  have hh : 1 ≤ H := by have := hr.large; omega
  have hn : 1 ≤ (batch s H:ℝ) := by exact_mod_cast hh.trans (batch_ge s H)
  have ht := (target_bounds s hh hl).2
  have hg : grid R s H ≤ (batch s H:ℝ)^4 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
    exact hr.fine.trans ((div_le_self (sq_nonneg _) (by norm_num)).trans
      (pow_le_pow_left₀ hr.size.le ht _))
  have he : (↑(endAt s H+1):ℝ) ≤ (4*s+7:ℝ)*batch s H := by
    unfold endAt
    push_cast
    linarith
  refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun a _ =>
    border (lower hR s H) H a).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 133120)) (by positivity))
    (by have := hr.pos; positivity) (by positivity)).trans_eq ?_
  unfold batch
  push_cast
  rw [pow_mul]
  ring

theorem far (hR : 1 < R) (s : ℕ) :
    ∀ᵐ x ∂phase, ∀ᶠ H in atTop, x ∉ danger R s H := by
  have h := summable_pow_mul_geometric_of_norm_lt_one ((4*s+6)*5)
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  exact volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
    (bc (h.mul_left _) (cost hR s))

end
end Tidal.Cluster
