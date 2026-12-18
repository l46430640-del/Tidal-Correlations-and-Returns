import Tidal.Rigidity.Algebra

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame
open Tides

/-! At a zero of s the derivative of the three coefficients
depends only on n, p and R. -/

variable {o : Orbit} {t : ℝ}

theorem vanish (hz : o.s t = 0) :
    o.j t = 0 ∧ wall o t = o.R t ∧ o.e t = o.p t^2 := by
  simp [Orbit.j,wall,Orbit.e,hz]

theorem values (hz : o.s t = 0) :
    a₀ o t = 4*(o.h t^2+o.R t^2)*o.p t^2-o.p t^4 ∧
    a₁ o t = -6*o.h t*o.p t^3 ∧ a₂ o t = 3*o.p t^4 := by
  obtain ⟨hj,hw,he⟩ := vanish hz
  simp only [a₀,a₁,a₂,evenPart,oddPart,hj,hw,he]
  exact ⟨by ring,by ring,by ring⟩

theorem rates (ht : o.a ≤ t) (hz : o.s t = 0) :
    HasDerivAt (a₀ o) (-12*o.n t*o.R t^2*o.p t^2) t ∧
    HasDerivAt (a₁ o) (-6*o.R t^2*o.p t^3) t ∧ HasDerivAt (a₂ o) 0 t := by
  obtain ⟨hj,hw,he⟩ := vanish hz
  have u := o.flow _ ht
  have hn := u.hn
  have hp : HasDerivAt o.p 0 t := by simpa [hz] using u.hp
  have hh : HasDerivAt o.h 0 t := by simpa [hj] using o.dh ht
  have hE : HasDerivAt o.e 0 t := by simpa [hj] using o.de ht
  have hJ : HasDerivAt o.j (o.R t*o.p t) t := by
    simpa [hz] using! u.hR.mul u.hs.sinh
  have hC : HasDerivAt (wall o) (-o.n t*o.R t) t := by
    simpa [hz] using! u.hR.mul u.hs.cosh
  refine ⟨?_,?_,?_⟩
  · convert! ((((((hh.pow 2).add (hC.pow 2)).const_mul 4).mul hE).sub (hE.pow 2)).sub
      (((hn.const_mul 4).mul hJ).mul ((hh.mul hJ).add (hC.mul hp)))) using 1
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,hj,hw,he]
    ring
  · convert! (((((hh.mul hE).sub (hn.mul (hJ.pow 2))).mul hp).add
      ((hC.mul hJ).mul hE)).const_mul (-6)) using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,hj,hw,he]
    ring
  simpa using! (hE.pow 2).const_mul 3

theorem north (s : ℝ) : tilt s 0 = -1 ∧ spin s 0 = 0 := by
  refine ⟨(div_eq_iff (cone_pos ..).ne').mpr ?_,by simp [spin]⟩
  simp [cone,sub_eq_add_neg,add_comm]

theorem surface (o : Orbit) (t : ℝ) :
    even o (t,0) = coeff o (t,0)*(a₀ o t-a₁ o t+a₂ o t) ∧ odd o (t,0) = 0 := by
  obtain ⟨he,ho⟩ := north (o.s t)
  constructor
  · simp only [even,h,z,he,ho,realPart]; ring
  simp [odd,z,ho]

theorem coeff_pos {x : Base} (hx : o.a ≤ x.1) : 0 < coeff o x := by
  rw [coeff_eq hx]
  have := lapse_pos hx x.2
  positivity

theorem coeff_derivative (ht : o.a < t) :
    HasDerivAt (fun v => coeff o (v,0)) ((4*o.h t+2*o.p t)*coeff o (t,0)) t := by
  have hh := lapse_pos ht.le 0
  have hd : HasDerivAt (fun v => lapse o v 0)
      (-(o.h t+o.p t/2)*lapse o t 0) t := by
    convert! dlapse ht.le 0 using 1
    simp only [tr,pose,Polar.rates,(north _).1]
    ring
  have he : (fun v => coeff o (v,0)) =ᶠ[𝓝 t] fun v => (lapse o v 0^4)⁻¹/8 :=
    (lt_mem_nhds ht).mono fun v hv => coeff_eq (x := (v,0)) hv.le
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! ((hd.pow 4).inv (by simp only [Pi.pow_apply]; positivity)).div_const 8 using 1
  rw [coeff_eq (x := (t,0)) ht.le]
  simp only [Pi.pow_apply]
  field_simp
  ring

end
end Tidal.Rigidity
