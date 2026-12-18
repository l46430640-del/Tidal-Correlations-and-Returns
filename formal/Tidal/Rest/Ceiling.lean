import Tidal.Instant.Launch
import Tidal.Uniqueness.Damped

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! A tail bound independent of speed or of any asymptotic
conditions. The derivative of the square is linear in the
two beams, so no comparison of their sizes is needed. -/

def profile (o : Orbit) (σ t : ℝ) := o.R t*beam o σ t
def light (o : Orbit) (t : ℝ) := profile o 1 t + profile o (-1) t
def ceiling (o : Orbit) (t : ℝ) := 8/3*√(light o t)/o.h t
def slope (o : Orbit) (σ t : ℝ) := 2*o.h t-σ*o.p t

variable {o : Orbit} {σ t : ℝ}

theorem profile_pos (ht : o.a ≤ t) (σ : ℝ) : 0 < profile o σ t :=
  mul_pos (o.rpos ht) (beam_pos ..)

theorem light_pos (ht : o.a ≤ t) : 0 < light o t :=
  add_pos (profile_pos ht _) (profile_pos ht _)

theorem ceiling_pos (ht : o.a ≤ t) : 0 < ceiling o t :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr (light_pos ht))) (o.hpos ht)

theorem light_bound (ht : o.a ≤ t) (θ : ℝ) : lapse o t θ ≤ √(light o t) := by
  apply le_sqrt_of_sq_le
  simpa only [light,profile,mul_add] using lapse_sq ht θ

theorem dsingle (ht : o.a ≤ t) (σ : ℝ) :
    HasDerivAt (profile o σ) (-(slope o σ t)*profile o σ t) t := by
  convert! (o.flow t ht).hR.mul (dbeam ht σ) using 1
  unfold profile decay slope; ring

theorem margin (ht : o.a ≤ t) (hσ : |σ| = 1) :
    o.h t*slope o σ t-o.j t^2 =
      3/4*o.h t^2 + (o.p t-σ*o.h t/2)^2 + (o.h t-2*o.n t)^2 + o.φ t := by
  have he := o.constraint ht
  unfold Orbit.e at he
  have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  unfold slope
  linear_combination he - o.h t^2*hs/4

theorem dlight (ht : o.a ≤ t) :
    ∃ d, HasDerivAt (light o) d t ∧
      d*o.h t + o.j t^2*light o t ≤ -(3/4)*o.h t^2*light o t := by
  have h (σ : ℝ) (hσ : |σ| = 1) :
      3/4*o.h t^2 ≤ o.h t*slope o σ t-o.j t^2 := by
    rw [margin ht hσ]
    linarith only [sq_nonneg (o.p t-σ*o.h t/2),sq_nonneg (o.h t-2*o.n t),o.φpos ht]
  refine ⟨_,(dsingle ht 1).add (dsingle ht (-1)),?_⟩
  unfold light
  linarith only [mul_le_mul_of_nonneg_right (h 1 (by simp)) (profile_pos ht 1).le,
    mul_le_mul_of_nonneg_right (h (-1) (by simp)) (profile_pos ht (-1)).le]

theorem dceiling (ht : o.a ≤ t) :
    ∃ d, HasDerivAt (ceiling o) d t ∧ d ≤ -√(light o t) := by
  have hh := o.hpos ht
  have hl := light_pos ht
  obtain ⟨d,hd,he⟩ := dlight ht
  refine ⟨_,((hd.sqrt hl.ne').const_mul (8/3)).div (o.dh ht) hh.ne',?_⟩
  field_simp
  rw [sq_sqrt hl.le]
  linarith only [he]

end
end Tidal.Rest
