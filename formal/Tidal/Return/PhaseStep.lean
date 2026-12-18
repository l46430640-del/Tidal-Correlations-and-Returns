import Tidal.Return.Endpoint

namespace Tidal.Turn
noncomputable section
open Set

def kasner (x : ℝ) := min (x / (1-x)) ((1-x) / x)
def shape (x : ℝ) := 2*x/(1+x^2)

theorem shape_sub (x y : ℝ) :
    shape x - shape y = 2*(x-y)*(1-x*y)/((1+x^2)*(1+y^2)) := by
  unfold shape
  field_simp
  ring

/-- The same factor controls the folded and the regular inverse estimates. -/
theorem shape_inverse {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 1-x*y ∧ |x-y| * (1-x*y) ≤ 2*|shape x - shape y| := by
  have hxy : |x-y| ≤ 1-x*y := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]
  refine ⟨hxy, ?_⟩
  have h1 : (1+x^2)*(1+y^2) ≤ 4 := by
    have ha : 1+x^2 ≤ 2 := by nlinarith [hx.1,hx.2]
    have hb : 1+y^2 ≤ 2 := by nlinarith [hy.1,hy.2]
    nlinarith [mul_le_mul ha hb (by positivity) (by norm_num)]
  have h2 : 0 ≤ 1-x*y := (abs_nonneg _).trans hxy
  have h3 := shape_sub x y
  rw [h3, abs_div, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (show 0 < (1+x^2)*(1+y^2) by positivity), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (x-y)) h2)]

theorem ideal_shape {G v : ℝ} (hv : 0 < v) (h : v < G) :
    let r := phaseR (G/2+v/2) v
    let u := target (G/2+v/2) v
    kasner r ∈ Icc (0:ℝ) 1 ∧ (G-u)/2 * shape (kasner r) = u := by
  let r := phaseR (G/2+v/2) v
  obtain ⟨hr, hr', he⟩ := phase_eq hv (show v < G/2+v/2 by linarith)
  change 0 < r at hr
  change r < 1 at hr'
  have hp := sub_pos.mpr hr'
  have hid : (G - v*(1-r))*r = v*((1-r)^2+r^2) := by
    change 2*(G/2+v/2)*r = v*(1+r^2) at he
    linarith
  change kasner r ∈ Icc (0:ℝ) 1 ∧ (G-v*(1-r))/2 * shape (kasner r) = v*(1-r)
  constructor
  · refine ⟨le_min (div_nonneg hr.le hp.le) (div_nonneg hp.le hr.le), ?_⟩
    rcases le_total r (1-r) with h | h
    · exact min_le_of_left_le ((div_le_one hp).mpr h)
    · exact min_le_of_right_le ((div_le_one hr).mpr h)
  have hq (x y : ℝ) (hy : 0 < y) : shape (x/y) = 2*x*y/(y^2+x^2) := by
    unfold shape
    field_simp
  have hm : shape (kasner r) = 2*r*(1-r)/((1-r)^2+r^2) := by
    rcases min_choice (r/(1-r)) ((1-r)/r) with heq | heq
    · rw [kasner, heq, hq _ _ hp]
    · rw [kasner, heq, hq _ _ hr, add_comm (r^2)]; ring
  rw [hm, ← mul_div_assoc, div_eq_iff (by positivity)]
  linarith only [congrArg (fun x => x*(1-r)) hid]

theorem phase_bound {G v w l : ℝ} (hv : 0 < v) (h : v < G)
    (hw : 0 < w) (hw' : w < G/2+l-w/2) (hl : 0 ≤ l)
    (herr : |w-target (G/2+v/2) v| ≤ 4*l) :
    let x := phaseR (G/2+l-w/2) w
    let y := kasner (phaseR (G/2+v/2) v)
    v*(x-y)^2 ≤ 42*l ∧ v*(|x-y| * (1-x*y)) ≤ 42*l := by
  let H := G/2+l-w/2
  let x := phaseR H w
  let y := kasner (phaseR (G/2+v/2) v)
  let u := target (G/2+v/2) v
  obtain ⟨hx, hx', he⟩ := phase_eq hw hw'
  obtain ⟨hy, he'⟩ := ideal_shape hv h
  have he1 : H * shape x = w := by
    change 2*H*x = w*(1+x^2) at he
    rw [shape, ← mul_div_assoc, div_eq_iff (by positivity)]
    linarith
  have he2 : (G-u)/2 * shape y = u := he'
  have hsy : 0 ≤ shape y := div_nonneg (mul_nonneg (by norm_num) hy.1) (by positivity)
  have hsy' : shape y ≤ 1 := (div_le_one (by positivity : 0 < 1+y^2)).mpr
    (by linarith [sq_nonneg (y-1)])
  have ht : 0 < H := hw.trans hw'
  have hc : |H - (G-u)/2| ≤ 3*l := by
    change |w-u| ≤ _ at herr
    unfold H
    rw [abs_le] at *
    constructor <;> linarith
  have ha : H*|shape x-shape y| ≤ 7*l := by
    rw [← abs_of_pos ht, ← abs_mul, mul_sub, he1,
      show w - H * shape y = w - u - (H-(G-u)/2)*shape y by linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hsy]
    have hq := mul_le_mul hc hsy' hsy (by positivity)
    change |w-u| ≤ _ at herr
    linarith
  obtain ⟨hgap,hxy⟩ := shape_inverse (x := x) ⟨hx.le,hx'.le⟩ hy
  have hv' : v ≤ 3*H := by unfold H; linarith
  have hh : v*(|x-y| * (1-x*y)) ≤ 42*l := by
    have hn := (abs_nonneg _).trans hgap
    linarith only [ha, mul_le_mul_of_nonneg_left hxy ht.le,
      mul_le_mul_of_nonneg_right hv' (mul_nonneg (abs_nonneg (x-y)) hn)]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ hv.le) hh, hh⟩
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _)

end
end Tidal.Turn
