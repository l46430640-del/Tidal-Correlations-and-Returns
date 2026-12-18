import Tidal.Curvature.Cuts

/-! Exact classification on the leading Weyl pulse. -/

open Complex
namespace Tidal.Cuts
noncomputable section

def pulse (a b : ℝ) (z : ℂ) :=
  traces (z*(1-2*z)) (z*(z-b)) (z*(z-a))

def side (a b y : ℝ) := (1+4*a*b-4*y)/(b*(1-2*y))

theorem side_decreases {a b : ℝ} (hb : 0 < b) (ha : b < a) (hs : a+b = 1)
    {x y : ℝ} (h : x < y) (hy : y < 1/2) : side a b y < side a b x := by
  have hm : 1-4*a*b = (a-b)^2 := by linarith [congrArg (fun r => r^2) hs]
  have hp : 0 < 1-4*a*b := by rw [hm]; exact sq_pos_of_pos (sub_pos.mpr ha)
  rw [side, side, div_lt_div_iff₀ (mul_pos hb (by linarith)) (mul_pos hb (by linarith))]
  linarith [mul_pos (mul_pos hb hp) (sub_pos.mpr h)]

def mu (a b : ℝ) (z : ℂ) := (z-a)/(z-b)

theorem geometry {a b : ℝ} (hb : 0 < b) (ha : b < a) (hs : a+b = 1)
    {z : ℂ} (hn : normSq z = a*b) :
    let μ := mu a b z
    0 < 1-2*z.re ∧ z-b ≠ 0 ∧ X μ = a/b ∧ Y μ = side a b z.re ∧
    μ.im = z.im*(a-b)/(b*(1-2*z.re)) ∧ pulse a b z = S μ := by
  have h0 : z ≠ 0 := normSq_pos.mp (hn.symm ▸ mul_pos (hb.trans ha) hb)
  have hy : 0 < 1 - 2*z.re := by
    have ht := sq_pos_of_pos (sub_pos.mpr ha)
    rw [normSq_apply] at hn
    nlinarith [sq_nonneg z.im, congrArg (fun r => r^2) hs]
  have hu : normSq (z-b) = b*(1-2*z.re) := by
    simp [normSq_apply]
    rw [normSq_apply] at hn
    linarith [congrArg (fun r => r*b) hs]
  have hv : normSq (z-a) = a*(1-2*z.re) := by
    simp [normSq_apply]
    rw [normSq_apply] at hn
    linarith [congrArg (fun r => r*a) hs]
  have hnz : z-b ≠ 0 := normSq_pos.mp (hu.symm ▸ mul_pos hb hy)
  let μ := (z-a)/(z-b)
  have hx : X μ = a/b := by
    rw [X, show μ = (z-a)/(z-b) by rfl, map_div₀, hu, hv]
    field_simp
  have hx' : 1 < X μ := hx.symm ▸ (one_lt_div hb).mpr ha
  have hμ : μ.im = z.im*(a-b)/(b*(1-2*z.re)) := by
    unfold μ
    rw [div_im,hu]
    simp only [sub_im,ofReal_im,sub_re,ofReal_re]
    ring
  have he : 1 + μ = (2*z-1)/(z-b) := by
    unfold μ
    have hs' : (a:ℂ) + b = 1 := by exact_mod_cast hs
    field_simp
    linear_combination -hs'
  have hY : Y μ = side a b z.re := by
    rw [Y, he, map_div₀, hu, side]
    congr 1
    norm_num [normSq_apply]
    rw [normSq_apply] at hn
    linarith
  have hp : pulse a b z = S μ := by
    rw [← normalize (mul_ne_zero h0 hnz) hx', pulse]
    congr 1
    · rw [he]; field_simp; ring
    · unfold μ; field_simp
  exact ⟨hy,hnz,hx,hY,hμ,hp⟩

theorem classify_pulse {a b : ℝ} (hb : 0 < b) (ha : b < a) (hs : a+b = 1)
    {z : ℂ} (hn : normSq z = a*b) (hz : z.im ≠ 0) :
    let s := pulse a b z
    let y := side a b z.re
    (s.im = 0 ∧ s.re < 0 ↔ y = a/b) ∧
    (s.im = 0 ∧ 1 < s.re ↔ y = 1) ∧
    (s.im = 0 ∧ 27/2 < s.re ↔ y = 1 ∧ a/b < 2) := by
  obtain ⟨hy,_,hx,hY,hm,hp⟩ := geometry hb ha hs hn
  have hx' : 1 < X (mu a b z) := hx.symm ▸ (one_lt_div hb).mpr ha
  have hμ : (mu a b z).im ≠ 0 := by
    rw [hm]
    exact div_ne_zero (mul_ne_zero hz (sub_pos.mpr ha).ne') (mul_pos hb hy).ne'
  dsimp only
  rw [hp]
  simpa only [hx, hY] using classify hx' hμ
theorem bit {z : ℝ} (hz : 0 < z) :
    (1+z)^2 < 2 ↔ z < Real.sqrt 2 - 1 := by
  rw [lt_sub_iff_add_lt, add_comm z, Real.lt_sqrt (by linarith : 0 ≤ 1+z)]

end
end Tidal.Cuts
