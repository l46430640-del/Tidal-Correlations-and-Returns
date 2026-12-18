import Tidal.Dual.Polar

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! Geodesics and complete metric circles, including either
orientation of the signed radial coordinate. -/

open scoped UpperHalfPlane

theorem geodesic (x : ℝ) : Isometry (fun s => map s x) := by
  refine isometry_iff_dist_eq.mpr fun s t =>
    cosh_strictMonoOn.injOn (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg) ?_
  rw [cosine,Real.dist_eq,cosh_abs,cosh_sub,sub_self,cos_zero,mul_one]

theorem center (x : ℝ) : map 0 x = map 0 0 := by
  apply UpperHalfPlane.ext_re_im
  · change χ 0 x = χ 0 0
    simp [χ]
  change Y 0 x = Y 0 0
  simp [Y,cone]

theorem distance (s x : ℝ) : dist (map s x) (map 0 0) = |s| := by
  rw [← center x,(geodesic x).dist_eq,Real.dist_eq,sub_zero]

theorem distance_center (z : ℍ) : cosh (dist z (map 0 0)) = time z := by
  obtain ⟨a,b,c⟩ := hyperboloid 0 0
  simp [norm,a,b,c]

theorem same_point {s : ℝ} (hs : s ≠ 0) (x y : ℝ) :
    map s x = map s y ↔ Torus.base x = Torus.base y := by
  have hc : cos (x-y) = 1 ↔ Torus.base x = Torus.base y := by
    rw [cos_eq_one_iff,eq_comm (a := Torus.base x),Torus.modulo]
    exact exists_congr fun k => by rw [Weaver.L]; constructor <;> intro <;> linarith
  rw [← hc,← dist_eq_zero,← cosh_strictMonoOn.injOn.eq_iff
    (mem_Ici.mpr (dist_nonneg (x := map s x) (y := map s y))) (mem_Ici.mpr (le_refl (0:ℝ))),cosine,cosh_zero]
  have hn := sinh_ne_zero.mpr hs
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination cosh_sq_sub_sinh_sq s - h
  intro h
  rw [h,mul_one,← sq,← sq,cosh_sq_sub_sinh_sq]

private theorem spatial (z : ℍ) : north z ^ 2 + east z ^ 2 = time z ^ 2 - 1 := by
  have h := norm z z
  rw [dist_self,cosh_zero] at h
  linear_combination h

theorem around {s : ℝ} (hs : s ≠ 0) {z : ℍ} (hz : dist z (map 0 0) = |s|) :
    ∃ x, map s x = z := by
  have ht := distance_center z
  rw [hz,cosh_abs] at ht
  have h : north z ^ 2 + east z ^ 2 = sinh s ^ 2 := by
    rw [spatial,← ht]
    linarith only [cosh_sq_sub_sinh_sq s]
  let w : ℂ := ⟨north z/sinh s,east z/sinh s⟩
  have hn := sinh_ne_zero.mpr hs
  have hw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
    change north z/sinh s*(north z/sinh s) + east z/sinh s*(east z/sinh s) = _
    field_simp
    linarith only [h]
  have hc : cos w.arg*sinh s = north z := by
    rw [Complex.cos_arg (norm_pos_iff.mp (by rw [hw]; exact one_pos)),hw,div_one]
    exact div_mul_cancel₀ _ hn
  have he : sin w.arg*sinh s = east z := by
    rw [Complex.sin_arg,hw,div_one]
    exact div_mul_cancel₀ _ hn
  obtain ⟨a,b,c⟩ := hyperboloid s w.arg
  refine ⟨w.arg,dist_eq_zero.mp
    (cosh_strictMonoOn.injOn (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr le_rfl) ?_)⟩
  rw [norm,a,b,c,hc,he,ht,cosh_zero]
  linear_combination -(spatial z)

end
end Tidal.Dual
