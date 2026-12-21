import Tidal.Pilot.Metric
import Tidal.Return.Flow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}

def Flight (h : Form) (γ : ℝ → Plane) (t : ℝ) :=
  HasDerivAt γ (h.drive t (γ t)) t

theorem Flight.dposition (hd : Flight h γ t) :
    HasDerivAt (fun u => γ u 0) (h.angle (t,γ t 0) (γ t 1)) t :=
  hasDerivAt_pi.mp hd 0

theorem Flight.dmomentum (hd : Flight h γ t) :
    HasDerivAt (fun u => γ u 1) (h.force (t,γ t 0) (γ t 1)) t :=
  hasDerivAt_pi.mp hd 1

theorem Flight.travel (hd : Flight h γ t) (hv : Form.Valid P h) :
    |deriv (fun u => γ u 0) t| < h.speed (t,γ t 0) := by
  rw [hd.dposition.deriv]
  exact Form.travel (hv.positive _) (hv.causal _) _

def gauge (x : ℝ) := log (1+x^2)

theorem dgauge (hd : HasDerivAt f v t) (hc : 0 ≤ C) (hv : |v| ≤ C*(1+|f t|)) :
    ∃ w, HasDerivAt (fun s => gauge (f s)) w t ∧ |w| ≤ 3*C := by
  refine ⟨_,((hd.pow 2).const_add 1).log (by simp only [Pi.pow_apply]; positivity),?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+f t^2),div_le_iff₀ (by positivity),
    abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
  have he : 2*|f t| *(1+|f t|) ≤ 3*(1+f t^2) := by
    linarith only [sq_abs (f t),sq_nonneg (1-|f t|)]
  exact (by linarith only [mul_le_mul_of_nonneg_left he hc])

theorem gauge_bound (hg : gauge v - gauge u ≤ C) (hu : |u| ≤ b) :
    |v| ≤ (1+b^2)*exp C := by
  have hp : 0 < 1+u^2 := by positivity
  have hz : 0 < 1+v^2 := by positivity
  have he := exp_le_exp.mpr hg
  rw [gauge,gauge,exp_sub,exp_log hp,exp_log hz,div_le_iff₀ hp,mul_comm] at he
  have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hq
  apply le_trans (b := 1+v^2) _ (he.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hq _) (exp_pos _).le))
  linarith only [sq_nonneg (1-|v|),sq_abs v,sq_nonneg v]

end
end Tidal.Pilot
