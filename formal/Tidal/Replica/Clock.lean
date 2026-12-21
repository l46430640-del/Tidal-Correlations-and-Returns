import Tidal.Replica.Impulse
import Tidal.Island.Causal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

def Reference.line (r : Reference) (γ : ℝ → ℝ) (t : ℝ) := r.angle (γ (r.clock t))

def density (s : Model) (γ : ℝ → ℝ) (T : ℝ) := s.curved (T,γ T)*s.sum (T,γ T)

theorem substitution (ha : r.o.a ≤ a) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ T in r.clock a..r.clock b, f T) =
      ∫ t in a..b, f (r.clock t)*r.o.n t := by
  refine (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := b) (g := f) (f := r.clock) (f' := r.o.n) ?_ ?_ ?_).symm
  · rw [uIcc_of_le hab]
    exact fun _ hu => (Reference.clock_diff (ha.trans hu.1)).continuousAt.continuousWithinAt
  · rw [min_eq_left hab,max_eq_right hab]
    exact fun _ hu => Reference.clock_diff (ha.trans hu.1.le)
  rw [min_eq_left hab,max_eq_right hab]
  exact fun _ hu => (r.o.npos (ha.trans hu.1.le)).le

variable {γ : ℝ → ℝ}

theorem integral (hab : a ≤ b) (h : ∀ t ∈ Icc a b, Copy s r t (γ (r.clock t))) :
    (∫ T in r.clock a..r.clock b, density s γ T) =
      ∫ t in a..b, Passage.action r.o (r.line γ t) t := by
  rw [substitution (h _ (left_mem_Icc.mpr hab)).1 hab]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  simp only [density,mul_assoc]
  exact (h t ht).intrinsic

theorem Copy.angular_speed (h : Copy s r t (γ (r.clock t))) {v : ℝ}
    (hv : HasDerivAt γ v (r.clock t))
    (hx : |v| ≤ AreaWave.a s.g.v (r.site t (γ (r.clock t)))) :
    ∃ w, HasDerivAt (r.line γ) w t ∧ |w| ≤ r.o.R t := by
  refine ⟨_,(r.angle_diff _).comp t (hv.comp t (Reference.clock_diff h.1)),?_⟩
  have hn := r.o.npos h.1
  rw [h.speed,le_div_iff₀ hn] at hx
  rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
  rw [mul_comm]
  exact Meridian.area h.1 _

end
end Tidal.Replica
