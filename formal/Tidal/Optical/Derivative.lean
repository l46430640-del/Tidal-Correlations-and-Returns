import Tidal.Optical.Hamilton

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

private theorem affine (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

theorem differentiate (b : Background) (z v : Space) :
    HasDerivAt (fun t : ℝ => square (b,z+t • v))
      (2*(form v (numerator (b,z))-form (numerator (b,z)) v)) 0 := by
  let w := fun t : ℝ => (b,z+t • v)
  have hq : HasDerivAt (fun t => (w t).2.1.2 0) (v.1.2 0) 0 := affine ..
  have hp : HasDerivAt (fun t => (w t).2.1.2 1) (v.1.2 1) 0 := affine ..
  have hm : HasDerivAt (fun t => (w t).2.1.1 0) (v.1.1 0) 0 := affine ..
  have hk : HasDerivAt (fun t => (w t).2.1.1 1) (v.1.1 1) 0 := affine ..
  have ht := ((hq.cos.const_mul (b 3)).const_sub (b 4))
  have hy := ((hq.cos.const_mul (b 2)).const_sub (b 1))
  have ha := ((hq.cos.const_mul (b 7)).const_add (b 6))
  have he : w 0 = (b,z) := by simp [w]
  have hd : HasDerivAt (fun t => transverse (w t))
      (v.1.2 1+b 7*sin (z.1.2 0)*v.1.2 0*z.1.1 0-
        connection (b,z)*v.1.1 0-b 8*v.1.1 1) 0 := by
    apply ((hp.sub (ha.mul hm)).sub (hk.const_mul (b 8))).congr_deriv
    simp only [he,connection]
    ring
  have hl : HasDerivAt (fun t => residual (w t))
      (v.1.1 1-b 3*sin (z.1.2 0)*v.1.2 0*z.1.1 0-twist (b,z)*v.1.1 0) 0 := by
    apply (hk.sub (ht.mul hm)).congr_deriv
    simp only [he,twist]
    ring
  have hh : HasDerivAt (fun t => height (w t)) (b 2*sin (z.1.2 0)*v.1.2 0) 0 := by
    apply hy.congr_deriv
    rw [he]
    ring
  apply ((hd.pow 2).add ((((hh.const_mul (b 0)).add
    ((hm.mul hh).pow 2)).add (hl.pow 2)).const_mul (b 5))).congr_deriv
  simp only [he,Pi.mul_apply,form_apply,numerator,Matrix.cons_val,Pi.zero_apply,
    impulse,first,second]
  ring

theorem canonical : Generates form regular energy field := by
  refine ⟨regular_open,energy_smooth,field_smooth,?_⟩
  intro b z h v
  have hh : 0 < square (b,z) := h
  have hl : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hd := partial_derivative regular_open energy_smooth h
  have hx := ((differentiate b z v).sqrt (by simpa using hh.ne')).const_mul (b 9)
  have ha : HasDerivAt (fun t : ℝ => energy (b,z+t • v)) (tangent energy b z v) 0 := by
    exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  apply (ha.unique hx).trans
  simp only [zero_smul,add_zero,field,map_smul,smul_apply,smul_eq_mul]
  ring

end
end Tidal.Optical
