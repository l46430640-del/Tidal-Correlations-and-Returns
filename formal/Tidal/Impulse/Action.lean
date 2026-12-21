import Tidal.Impulse.Force
import Tidal.Pilot.Flight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing
variable {γ : ℝ → Plane} {s : ℝ}

def reserve (o : Orbit) (κ M s t : ℝ) := 3*cost M*(-o.h s*radius o κ t-2*o.n t)

def budget (M : ℝ) := 3*cost M*(M^2+2*M)

def box (M A : ℝ) := (1+A^2)*exp (budget M)

theorem dclock (ht : o.a ≤ t) (κ : ℝ) : HasDerivAt (clock o κ) (o.n t) t :=
  (o.dT ht).add_const κ

theorem dradius (ht : o.a ≤ t) (κ : ℝ) :
    HasDerivAt (radius o κ) (radius o κ t*(-o.n t)) t := (dclock ht κ).neg.exp

theorem dreserve (ht : o.a ≤ t) (κ M s : ℝ) :
    HasDerivAt (reserve o κ M s) (3*cost M*(radius o κ t*o.h s*o.n t+o.φ t)) t := by
  apply ((((dradius ht κ).const_mul (-o.h s)).sub
    ((o.flow t ht).hn.const_mul 2)).const_mul (3*cost M)).congr_deriv
  ring

theorem reserve_le (hl : Limit o κ c M) (hs : o.a ≤ s) (ht : o.a ≤ t) :
    reserve o κ M s t - reserve o κ M s s ≤ budget M := by
  have hh := o.hpos hs
  have h₁ := (o.h_le le_rfl hs).trans hl.energy
  have hn := ((o.n_lt hs).le.trans (o.h_le le_rfl hs)).trans hl.energy
  have hr := radius_pos o κ t
  have hm := mul_le_mul h₁ (hl.radius_le hs) (radius_pos ..).le (hh.le.trans h₁)
  rw [reserve,reserve,← mul_sub,budget]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (cost_nonneg hl.one))
  linarith only [hn,hm,mul_pos hh hr,o.npos ht]

theorem expense (hl : Limit o κ c M) (ha : o.a ≤ s) (hs : s ≤ t) (hz : |a| ≤ cost M*
    (radius o κ t*o.h t+o.φ t/o.n t)*(1+|ρ|)) :
    |a*o.n t| ≤ cost M*(radius o κ t*o.h s*o.n t+o.φ t)*(1+|ρ|) := by
  have hn := o.npos (ha.trans hs)
  have hc := cost_nonneg hl.one
  rw [abs_mul,abs_of_pos hn]
  apply (mul_le_mul_of_nonneg_right hz hn.le).trans
  rw [mul_right_comm,mul_assoc (cost M),add_mul,div_mul_cancel₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (o.h_le ha hs) (radius_pos ..).le) hn.le) _) hc) (by positivity)

end
end Tidal.Impulse
