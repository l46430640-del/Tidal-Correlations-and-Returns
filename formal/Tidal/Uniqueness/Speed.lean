import Tidal.Duration.Schedule

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! Backward comparison at the limiting section. The diagonal
term is kept signed, which matters for zero Killing momentum. -/

def gap (x y : ℝ → ℝ) (t : ℝ) := x t ^ 2 + y t ^ 2

theorem backward {x y w : ℝ → ℝ}
    (he : ∀ᶠ t in atTop, ∃ X Y a b W, HasDerivAt x X t ∧ HasDerivAt y (Y-a*y t) t ∧
      HasDerivAt w W t ∧ |X| ≤ b*(|x t|+|y t|) ∧ |Y| ≤ b*(|x t|+|y t|) ∧
      0 ≤ b ∧ 0 ≤ W-4*b ∧ 2*a ≤ W-4*b)
    (hz : Tendsto (fun t => exp (w t) * gap x y t) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, x t = 0 ∧ y t = 0 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop s] with t ht
  have hh : exp (w t)*gap x y t ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [eventually_ge_atTop t] with u hu
    have hm : MonotoneOn (fun v => exp (w v)*gap x y v) (Icc t u) := by
      apply Turn.increasing
      intro v hv
      obtain ⟨X,Y,a,b,W,hx,hy,hw,hX,hY,hb,hW,ha⟩ := hs v (ht.trans hv.1)
      refine ⟨_,hw.exp.mul ((hx.pow 2).add (hy.pow 2)),?_⟩
      unfold gap
      norm_num
      have h1 := neg_le_abs (X*x v)
      have h2 := neg_le_abs (Y*y v)
      rw [abs_mul] at h1 h2
      have hl : 0 ≤ W*(x v^2+y v^2)+(2*x v*X+2*y v*(Y-a*y v)) := by
        have hs : (|x v|+|y v|)^2 ≤ 2*(x v^2+y v^2) := by
          nlinarith only [sq_nonneg (|x v|-|y v|),sq_abs (x v),sq_abs (y v)]
        linarith only [h1,h2,mul_le_mul_of_nonneg_right hX (abs_nonneg (x v)),
          mul_le_mul_of_nonneg_right hY (abs_nonneg (y v)),
          mul_le_mul_of_nonneg_left hs hb,mul_nonneg hW (sq_nonneg (x v)),
          mul_le_mul_of_nonneg_right ha (sq_nonneg (y v))]
      linarith only [mul_nonneg (exp_pos (w v)).le hl]
    exact hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hh' := nonpos_of_mul_nonpos_right hh (exp_pos _)
  unfold gap at hh'
  constructor <;> nlinarith [sq_nonneg (x t),sq_nonneg (y t)]

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

theorem same (hp : Flight o a p) (hr : Flight o a r)
    (he : ∃ᶠ t in atTop, p t 0-r t 0 = 0 ∧ p t 1-r t 1 = 0) : p 0 = r 0 := by
  obtain ⟨t,⟨h0,h1⟩,ht⟩ := (he.and_eventually (eventually_ge_atTop 0)).exists
  have hh : p t = r t := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    exact sub_eq_zero.mp h1
  apply sheet_inj a (State.chart o 0) ht
  exact (hp.eq ht).symm.trans (hh.trans (hr.eq ht))

end
end Tidal.Uniqueness
