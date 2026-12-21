import Tidal.Panorama.Readings

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

def parameter (x : ℝ) := x+√(x^2-1)
def major (x : ℝ) := parameter x/(2*x)
def radius (x : ℝ) := 1/(2*x)

theorem shape (hx : 1 < x) :
    Pencil.Shape (parameter x) (radius x) (major x) (1-major x) := by
  have hp := zero_lt_one.trans hx
  have hh : 0 ≤ x^2-1 := by nlinarith only [hx]
  refine ⟨hx.trans_le (le_add_of_nonneg_right (sqrt_nonneg _)),by unfold radius; positivity,
    by unfold major radius; ring,?_,by ring⟩
  unfold major radius parameter
  field_simp
  linear_combination -sq_sqrt hh

theorem identify (hx : 1 < x) (hy : 1 < y) (he : y+1/y = 2*x) : parameter x = y := by
  have hp := zero_lt_one.trans hy
  have hh : 1/y < y := ((div_lt_one (zero_lt_one.trans hy)).mpr hy).trans hy
  unfold parameter
  rw [add_comm,← eq_sub_iff_add_eq]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by linarith only [he,hh])).mp
  rw [sq_sqrt (by nlinarith only [hx])]
  field_simp at he
  linarith only [he]

theorem parameter_eq (a : Train) (i : ℕ) : parameter (ratio a i) = Q a i :=
  identify (one a i) (high a i) (sum a i)

theorem below (hx : 1 < x) : 1/2 < major x := by
  obtain ⟨h₁,h₂⟩ := (shape hx).gaps
  linarith

theorem product (hx : 1 < x) :
    4*major x*(1-major x) = (1/x)^2 := by
  rw [mul_assoc,(shape hx).product,radius]
  ring

theorem root_change (hx : 1 < x) (hy : 1 < y) :
    |major x-major y|^2 ≤ |1/x-1/y|/2 := by
  have h₁ := below hx
  have h₂ := below hy
  have hp : 0 < 1/x := by have := zero_lt_one.trans hx; positivity
  have hq : 0 < 1/y := by have := zero_lt_one.trans hy; positivity
  have hu : |(1/x)^2-(1/y)^2| ≤ |1/x-1/y| * 2 := by
    rw [sq_sub_sq,mul_comm,abs_mul,abs_of_pos (add_pos hp hq)]
    exact mul_le_mul_of_nonneg_left (by linarith only [(div_lt_one (zero_lt_one.trans hx)).mpr hx,(div_lt_one (zero_lt_one.trans hy)).mpr hy])
      (abs_nonneg _)
  rw [sq_abs]
  rcases le_total (major x) (major y) with h|h
  · linarith only [(abs_le.mp hu).2,product hx,product hy,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁.le)]
  linarith only [(abs_le.mp hu).1,product hx,product hy,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂.le)]

namespace Estimate
variable (e : Estimate a i x) (f : Site a i t)
include e f

theorem speed :
    |1/x-1/localRatio a.o t| ≤ 66*err a i := by
  have hx := zero_lt_one.trans e.large
  have ht := zero_lt_one.trans_le f.ge
  have he := err_pos a i
  have hh := (abs_sub_le x (ratio a i) (localRatio a.o t)).trans
    (add_le_add e.close ((abs_sub_comm ..).le.trans f.size_ratio))
  rw [one_div,one_div,inv_sub_inv hx.ne' ht.ne',abs_div,abs_mul,
    abs_of_pos hx,abs_of_pos ht,abs_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left f.bracket.1 he.le,
    mul_le_mul_of_nonneg_right e.large.le (mul_pos he ht).le]

theorem axis :
    |major x-major (localRatio a.o t)| ≤ 6*small a i := by
  have hp : 0 < small a i := exp_pos _
  have hu := (Zoom.Chart.rad (chartAt a 0 t 0) f.active).2
  have ht : 1 < localRatio a.o t := (one_lt_div f.unit).mpr hu
  apply le_of_sq_le_sq _ (by positivity)
  have h := e.speed f
  unfold err at h
  linarith only [root_change e.large ht,h,sq_nonneg (small a i)]

end Estimate

end
end Tidal.Panorama
