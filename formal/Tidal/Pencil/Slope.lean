import Tidal.Pencil.Triangle

open Set Filter Topology Real
namespace Tidal.Pencil
noncomputable section
open Tidal.Residue
open scoped Classical

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def L (m : Z R) := (1+2*m)*(2-m*(1+m))/((1+m)*(1+m*(1+m)))

variable {m : Z R}

theorem log_slope (hx : 1 < x m) : 0 < ns ((1+m)*(1+m*(1+m))) := by
  apply ns_pos.mpr
  refine mul_ne_zero ?_ (regular hx)
  intro he
  rw [eq_neg_of_add_eq_zero_right he] at hx
  simp [norm,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] at hx

theorem L_hit (hx : 1 < x m) (hy : y m = x m) : (L m).re < 0 := by
  unfold L
  rw [re_div,div_lt_iff₀ (log_slope hx),zero_mul]
  have h1 : m.re = -1/2 := by linarith only [side m,hy]
  have h2 := norm m
  rw [h1] at h2
  rw [quad,hy]
  have ht := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x m+2 by linarith))
    (show 0 < 4*x m-1 by linarith)
  simp only [cx,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat,h1]
  linarith only [ht,congrArg (fun r => (2+x m)*(1-x m)*r) h2]

theorem L_era (hx : 1 < x m) (hy : y m = 1) (hz : m.im ≠ 0) : (L m).re < 0 := by
  have h1 : m.re = -x m/2 := by linarith only [side m,hy]
  have h2 := norm m
  rw [h1] at h2
  have hu : x m < 4 := by nlinarith [sq_pos_of_ne_zero hz]
  have hv := mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hx))
    (show 0 < 2*x m+1 by linarith)
  unfold L
  rw [re_div,div_lt_iff₀ (log_slope hx),zero_mul,quad,hy]
  generalize x m = X at h1 h2 hv ⊢
  simp only [cx,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat,h1]
  ring_nf
  have he : m.im^2 = X-X^2/4 := by linarith only [h2]
  rw [show m.im^4 = (m.im^2)^2 by ring,he]
  linarith only [hv]

theorem inside (hx : 1 < x m) (hy : y m ≠ 1) (hz : m.im = 0) :
    0 < (S m).re ∧ (S m).re < 1 := by
  have he : m = cx m.re := by ext <;> simp [cx,hz]
  have hs : S m = cx (index (1+m.re*(1+m.re)) (m.re*(1+m.re))) := by
    conv_lhs => rw [he]
    simp only [S,index,map_div₀,map_mul,map_add,map_pow,map_one,map_ofNat]
  rw [side,norm,hz] at hy
  rw [norm,hz] at hx
  have hp : 0 < 1+m.re*(1+m.re) := by nlinarith [sq_nonneg (1+2*m.re)]
  have hm : m.re*(1+m.re) ≠ 0 := mul_ne_zero (by intro h; rw [h] at hx; norm_num at hx)
    (by intro h; nlinarith)
  rw [hs,cx,QuadraticAlgebra.algebraMap_re,index]
  refine ⟨div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hm)) (by positivity),
    (div_lt_one (by positivity)).mpr ?_⟩
  have h1 : m.re-1 ≠ 0 := by intro h; nlinarith
  have h2 : m.re+2 ≠ 0 := by intro h; apply hy; nlinarith
  have h3 : 2*m.re+1 ≠ 0 := by intro h; nlinarith
  linarith only [mul_pos (mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero h2))
    (sq_pos_of_ne_zero h3)]

theorem hit_neg {u : R} (h : 1 < u) : hit u < 0 := by
  have hu := zero_lt_one.trans h
  have hv := sub_pos.mpr h
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem era_gt {u : R} (h : 1 < u) (h' : u < 4) : 1 < era u := by
  have hu := zero_lt_one.trans h
  have hv := sub_pos.mpr h
  unfold era
  rw [one_lt_div (by positivity)]
  linarith only [mul_pos (sub_pos.mpr h') (sq_pos_of_pos (by linarith : 0 < 2*u+1))]

theorem bit {u : R} (h : 1 < u) : 27/2 < era u ↔ u < 2 := by
  have hv := sub_pos.mpr h
  have hp : 0 < 2*u^2-2*u+1 := by nlinarith [sq_nonneg (2*u-1)]
  rw [era,lt_div_iff₀ (by positivity)]
  constructor
  · intro he
    by_contra! hu
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) hp.le]
  intro he
  linarith only [mul_pos (sub_pos.mpr he) hp]

end
end Tidal.Pencil
