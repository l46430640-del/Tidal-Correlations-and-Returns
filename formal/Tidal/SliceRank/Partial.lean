import Tidal.SliceRank.Factors
import Tidal.SliceRank.Rates
import Tidal.SliceRank.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Circuit (wave)
open Complex (I)

def first (o : Orbit) (t : ℝ) := L (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)
def second (o : Orbit) (t : ℝ) := M (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)

def factor (o : Orbit) (t θ : ℝ) := (coeff o (t,θ) : ℂ)*wave o t θ^2

theorem temporal (ht : o.a < t) (θ : ℝ) :
    HasDerivAt (fun u => scalar o (u,θ)) (factor o t θ*(first o t).eval (wave o t θ)) t := by
  have he : ∀ᶠ u in 𝓝 t, scalar o (u,θ) = (coeff o (u,θ):ℂ)*wave o u θ^2*
      ((a₀ o u:ℂ)+a₁ o u*wave o u θ+a₂ o u*wave o u θ^2) :=
    (lt_mem_nhds ht).mono fun _ hu => expression hu.le θ
  obtain ⟨ha,hb,hc⟩ := rates ht.le
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! variation (time_weight ht θ) (time_phase ht.le θ) ha hb hc using 1
  push_cast
  exact (radial_rate (Tides.phase_norm (pose_valid ht.le θ)) _ _ _ _ _ _ _ _ _).symm

theorem spatial_deriv (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun u => scalar o (t,u))
      (-I*(factor o t θ)*(second o t).eval (wave o t θ)/o.R t) θ := by
  simp_rw [expression ht]
  convert! variation (angle_weight o t θ) (angle_phase o t θ) (hasDerivAt_const θ (a₀ o t))
    (hasDerivAt_const θ (a₁ o t)) (hasDerivAt_const θ (a₂ o t)) using 1
  push_cast
  rw [← Complex.ofReal_sinh,← Complex.ofReal_cosh]
  rw [angular_rate (show ‖wave o t θ‖ = 1 from Tides.phase_norm (pose_valid ht θ))]
  have hr := (o.rpos ht).ne'
  rw [div_eq_iff (by exact_mod_cast hr : (o.R t:ℂ) ≠ 0)]
  simp only [Cubic.eval,second,M,angular,factor,wall,Orbit.j,a₀,a₁,a₂]
  push_cast
  ring

end
end Tidal.SliceRank
