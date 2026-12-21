import Tidal.Kinetic.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

def projection (o : Orbit) (t u : ℝ) := o.p u*cos (t-u)-o.j u*sin (t-u)

theorem project (hu : o.a ≤ u) (t : ℝ) :
    HasDerivAt (projection o t)
      ((1-stiffness o u)*(o.j u*cos (t-u)+o.p u*sin (t-u)) + o.n u*o.j u*sin (t-u)) u := by
  have hd := (hasDerivAt_id' u).const_sub t
  obtain ⟨hp,hj⟩ := harmonic_eq hu
  apply ((hp.mul hd.cos).sub (hj.mul hd.sin)).congr_deriv
  ring

theorem Trial.projected (h : Trial o ε) (hu : u ∈ Icc (0:ℝ) 4) (t : ℝ) :
    ‖deriv (projection o t) u‖ ≤ 11*ε^2 := by
  rw [(project (h.domain hu.1) t).deriv,Real.norm_eq_abs]
  obtain ⟨_,hn,_,hp,hj⟩ := h.bounds hu.1
  have ha := h.close hu
  rw [abs_sub_comm] at ha
  have hv : |o.n u| ≤ ε := (abs_of_pos (o.npos (h.domain hu.1))).trans_le hn
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul (o.n u*o.j u),abs_mul (o.n u)]
  have hi : |o.j u*cos (t-u)+o.p u*sin (t-u)| ≤ ε+ε := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hj)
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hp)
  have he := h.pos
  calc
    _ ≤ 5*ε*(ε+ε)+ε*ε*1 :=
      add_le_add (mul_le_mul ha hi (abs_nonneg _) (by positivity)) (mul_le_mul
        (mul_le_mul hv hj (abs_nonneg _) he.le) (abs_sin_le_one _) (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem Trial.harmonic (h : Trial o ε) (ht : t ∈ Icc (0:ℝ) 4) :
    |o.p t-ε*cos t| ≤ 44*ε^2 := by
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := projection o t) (fun u (hu : u ∈ Icc 0 t) =>
      (project (h.domain hu.1) t).differentiableAt)
    (fun u hu => h.projected (Icc_subset_Icc_right ht.2 hu) t) (convex_Icc ..)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simp only [projection,sub_self,sub_zero,cos_zero,sin_zero,mul_one,mul_zero,zero_mul,
    Real.norm_eq_abs,h.kick,Orbit.j,h.zero,sinh_zero,abs_of_nonneg ht.1] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)]

end
end Tidal.Kinetic
