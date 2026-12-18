import Tidal.Precision.Triangle

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

/-! With the two extreme squared radii normalized to have sum one,
the middle one is a coordinate along the arc. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {H P h z r k a b t j : R} {X Y Z' : Z R}

def leg (H P h z a b : R) := ns (leading H P h z a b) / Precision.common H P h z

theorem center (e : Sweep H P r k a b) (hu : h^2+z^2 = 1)
    (hle : ns (leading H P h z a b) ≤ ns (side H P h z a)) :
    let j := leg H P h z a b
    0 < 4-2*j ∧ (1+4*k^2-j)/(4-2*j) = (point H P h z).re := by
  let d := Precision.common H P h z
  have hd : 0 < d := Precision.common_pos e hu
  have hl := Precision.leg e hu (c := a) (.inl rfl)
  have hj : leg H P h z a b ≤ a :=
    (div_le_iff₀ hd).mpr (hle.trans_eq (hl.trans (mul_comm ..)))
  have hp := e.sizes.1
  have hc : 0 < 4-2*leg H P h z a b := by linarith only [hj,hp]
  refine ⟨hc,(div_eq_iff hc.ne').mpr ?_⟩
  have hs : cx b+cx a = (1:Z R) := by rw [← map_add,add_comm,e.sum,map_one]
  have he : leading H P h z a b = (2*cx H*cx P)*(1-2*point H P h z) := by
    rw [leading,side,side]
    linear_combination 2*cx H*cx P*hs
  have hr := e.radius_eq hu
  have hw : ns (1-2*point H P h z) = 1+4*k^2-4*(point H P h z).re := by
    rw [← hr]
    simp only [ns_eq,two_mul,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    ring
  have hv := (div_mul_cancel₀ (ns (leading H P h z a b)) hd.ne')
  change leg H P h z a b * Precision.common H P h z = _ at hv
  rw [he,map_mul,hw,Precision.common] at hv
  have hb := (ns_pos.mpr (base_ne e)).ne'
  exact mul_left_cancel₀ hb (by linear_combination -hv)

theorem size (e : Sweep H P r k a b) (h z : R) :
    Precision.common H P h z = 16*H^4*k^2*(1-2*(point H P h z).re) := by
  have he : P^2 = 4*H^2*k^2 := e.equation.symm.trans (by rw [← e.product]; ring)
  have hh : ns (2*cx H*cx P) = 16*H^4*k^2 := by
    rw [show 2*cx H*cx P = cx (2*H*P) by rw [map_mul,map_mul,map_ofNat]]
    simp only [ns_eq,cx,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
      mul_pow,he]
    ring
  rw [Precision.common,hh]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem separation {d : R} (hx : X = -(Y+Z')) (h₁ : ns X = d*j)
    (h₂ : ns Y = d*t) (h₃ : ns Z' = d*(1-t)) :
    ns (X-Y) = d*(2*j+3*t-1) := by
  have he : ns (X-Y) = 2*ns X+2*ns Y-ns Z' := by
    rw [hx]
    simp only [ns_eq,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]
    ring
  rw [he,h₁,h₂,h₃]
  ring

theorem rate_pos (e : Sweep H P r k a b) (hu : h^2+z^2 = 1) (ht : 0 < t) :
    0 < Instant.rate k (point H P h z).re t := by
  have hh := e.radius_eq hu
  rw [ns_eq] at hh
  have hx := e.small
  have hk := e.radius
  have hv : -k ≤ (point H P h z).re := by nlinarith [sq_nonneg (point H P h z).im]
  exact div_pos (by linarith) (Instant.gap e.toShape ht)

end
end Tidal.Dial
