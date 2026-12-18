import Tidal.Return.Scalar

/-!
Recover the scalar outgoing speed. For a departure with H = g + v/2,
the positive root of x^2 (2g+x) = v^2 (2g-v) is v(1-r). A comparison
of the square roots remains uniform even as this root approaches zero.
-/

namespace Tidal.Turn
noncomputable section
open Set

def phaseR (H v : ℝ) := v / (H + Real.sqrt (H^2-v^2))
def target (H v : ℝ) := v * (1 - phaseR H v)

theorem phase_eq {H v : ℝ} (hv : 0 < v) (h : v < H) :
    0 < phaseR H v ∧ phaseR H v < 1 ∧ 2*H*phaseR H v = v*(1+(phaseR H v)^2) := by
  have hs := Real.sqrt_nonneg (H^2-v^2)
  have hp : 0 < H + Real.sqrt (H^2-v^2) := by linarith
  have he : v*phaseR H v = H - Real.sqrt (H^2-v^2) := by
    rw [phaseR, ← mul_div_assoc, div_eq_iff hp.ne']
    linarith [Real.sq_sqrt (show 0 ≤ H^2-v^2 by nlinarith)]
  have hi : phaseR H v * (H + Real.sqrt (H^2-v^2)) = v := div_mul_cancel₀ _ hp.ne'
  refine ⟨div_pos hv hp, (div_lt_one hp).mpr (by linarith), ?_⟩
  linarith [congrArg (fun x => x*phaseR H v) he]

theorem target_eq {G v : ℝ} (hv : 0 < v) (h : v < G) :
    let u := target (G/2+v/2) v
    0 < u ∧ u^2*(G+u) = v^2*(G-v) := by
  obtain ⟨hr, hr', he⟩ := phase_eq hv (show v < G/2+v/2 by linarith)
  let r := phaseR (G/2+v/2) v
  change 0 < v*(1-r) ∧ (v*(1-r))^2*(G+v*(1-r)) = v^2*(G-v)
  refine ⟨mul_pos hv (sub_pos.mpr hr'), ?_⟩
  change 2*(G/2+v/2)*r = v*(1+r^2) at he
  linarith only [congrArg (fun x => x*v^2*(2-r)) he]

private theorem slope {G u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |w-u| * Real.sqrt G ≤ |w*Real.sqrt (G+w)-u*Real.sqrt (G+u)| := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      (y-x)*Real.sqrt G ≤ y*Real.sqrt (G+y)-x*Real.sqrt (G+x) := by
    have ha : Real.sqrt G ≤ Real.sqrt (G+y) := Real.sqrt_le_sqrt (by linarith)
    have hb : Real.sqrt (G+x) ≤ Real.sqrt (G+y) := Real.sqrt_le_sqrt (by linarith)
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hxy), mul_le_mul_of_nonneg_left hb hx]
  rcases le_total u w with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux _ _ hu h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (w*_) (u*_), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux _ _ hw h).trans (le_abs_self _)

private theorem offset {G w l : ℝ} (hw : 0 < w) (hw' : w ≤ G) (hl : 0 ≤ l) :
    |w*Real.sqrt (G+w) - w*Real.sqrt (G+2*l+w)| ≤ Real.sqrt G * l := by
  have hg := hw.trans_le hw'
  have hu : Real.sqrt G ≤ Real.sqrt (G+w) := Real.sqrt_le_sqrt (by linarith)
  have hv : Real.sqrt G ≤ Real.sqrt (G+2*l+w) := Real.sqrt_le_sqrt (by linarith)
  have hc : Real.sqrt (G+w) ≤ Real.sqrt (G+2*l+w) := Real.sqrt_le_sqrt (by linarith)
  have hb : w ≤ Real.sqrt G * Real.sqrt G := by rwa [Real.mul_self_sqrt hg.le]
  have hh : 2 * w ≤ Real.sqrt G * (Real.sqrt (G+w)+Real.sqrt (G+2*l+w)) := by
    linarith [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg G),
      mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg G)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hc hw.le))]
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (G+w)+Real.sqrt (G+2*l+w) by positivity)
  linarith [mul_le_mul_of_nonneg_right hh hl,
    congrArg (fun y => w*y) (Real.sq_sqrt (show 0 ≤ G+w by linarith)),
    congrArg (fun y => w*y) (Real.sq_sqrt (show 0 ≤ G+2*l+w by linarith))]

theorem recover {G v w l : ℝ} (hw : 0 < w) (hw' : w ≤ v) (h : v < G) (hl : 0 ≤ l)
    (hj : |Real.sqrt ((G+2*l+w)*w^2) - Real.sqrt ((G-v)*v^2)| ≤ 3*Real.sqrt G*l) :
    |w - target (G/2+v/2) v| ≤ 4*l := by
  have hv := hw.trans_le hw'
  have hg := hv.trans h
  let u := target (G/2+v/2) v
  obtain ⟨hu, he⟩ := target_eq hv h
  have ht : Real.sqrt ((G-v)*v^2) = u*Real.sqrt (G+u) := by
    rw [mul_comm, ← he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le]
  rw [ht, mul_comm _ (w^2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le] at hj
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hg)
  have ho := offset hw (hw'.trans h.le) hl
  have hi := abs_sub_le (w*Real.sqrt (G+w)) (w*Real.sqrt (G+2*l+w)) (u*Real.sqrt (G+u))
  exact (slope (G:=G) hu.le hw.le).trans (hi.trans (by linarith))

/-- A factored defect. Only first differences of the integrals of I' and
g' are needed to estimate first differences of the return map. -/
theorem factored {G v : ℝ} (hv : 0 < v) (h : v < G) (w l : ℝ) :
    let u := target (G/2+v/2) v
    (w-u)*(G*(w+u) + w^2+w*u+u^2) =
      ((G+2*l+w)*w^2-(G-v)*v^2) - 2*l*w^2 := by
  dsimp only
  linarith only [(target_eq hv h).2]

end
end Tidal.Turn
