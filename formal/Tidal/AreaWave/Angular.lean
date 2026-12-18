import Tidal.AreaWave.Fields

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! The two angular derivatives agree with the quadratures.
Both discrepancies solve the same scalar equation. -/

theorem primitive_ang {f : ℝ → ℝ} {g : Scalar} (h : ContDiff ℝ ∞ (primitive f g)) (x : ℝ) :
    ang (primitive f g) (0,x) = deriv f x := by
  have hh := (angular (R := 0) (x := x) (h.differentiable (by simp) (0,x))).deriv
  simpa only [primitive_zero] using hh.symm

theorem defect {v : Sheet} {F : Scalar} (hs : ContDiff ℝ ∞ F)
    (hd : ContDiff ℝ ∞ (d v))
    (h0 : ∀ x, F (0,x) = 0)
    (ht : ∀ p, Along p T F ((d v p-1)*F p)) (p : Point) : F p = 0 := by
  apply linear_zero (f := fun t => F (t,p.2)) (g := fun t => d v (t,p.2)-1)
    isOpen_univ ordConnected_univ (mem_univ _) (mem_univ p.1) _ _ (h0 p.2)
  · exact fun t _ => ((hd.continuous.comp
      (continuous_id.prodMk continuous_const)).sub continuous_const).continuousAt
  exact fun t _ => at_time hs.contDiffAt (ht (t,p.2))

variable {r : ℝ} {q : Weaver.Data} {v : Point → Fin 6 → ℝ}
  {p : Point} {x : ℝ}

namespace Frame
variable (g : Frame r q v)
include g

theorem y_equal (p : Point) : 2*a v p*ang (length q v) p = y v p := by
  apply sub_eq_zero.mp
  apply defect (F := fun p => 2*a v p*ang (length q v) p-y v p) _
    (contDiff_iff_contDiffAt.mpr fun p => g.solve.sm_d (mem_univ _)) _ _ p
  · apply contDiff_iff_contDiffAt.mpr
    intro r
    exact ((contDiffAt_const.mul (g.solve.sm_a (mem_univ _))).mul
      (second g.sm_length.contDiffAt X)).sub (g.solve.sm_y (mem_univ _))
  · intro x
    have he : ang (length q v) (0,x) = deriv q.U x := primitive_ang g.sm_length x
    rw [he,g.initial_a,(g.ready x).2.2.2.1]
    ring
  intro y₀
  have hh := g.solve
  have he : Along y₀ T (ang (length q v)) (ang (w v) y₀/2) :=
    mix g.sm_length.contDiffAt (Eventually.of_forall g.Tlength)
      ((value (q := X) (hh.sm_w (mem_univ _))).divConst 2)
  apply ((((hh.Ta (mem_univ _)).scale 2).mul he).sub (hh.Ty (mem_univ _))).eq
  ring

theorem Xscale (p : Point) :
    Along p X (scale r q v) (-scale r q v p*y v p/a v p) := by
  apply (Xarea.mul (((value g.sm_length.contDiffAt).scale (-2)).exp)).eq
  rw [← g.y_equal]
  unfold scale ang X
  have := a_pos v p
  field_simp
  ring

theorem z_equal (p : Point) :
    a v p*ang (shift r q v) p = scale r q v p*z v p := by
  apply sub_eq_zero.mp
  apply defect (F := fun p => a v p*ang (shift r q v) p-scale r q v p*z v p) _
    (contDiff_iff_contDiffAt.mpr fun p => g.solve.sm_d (mem_univ _)) _ _ p
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    exact ((g.solve.sm_a (mem_univ _)).mul (second g.sm_shift.contDiffAt X)).sub
      (g.sm_scale.contDiffAt.mul (g.solve.sm_z (mem_univ _)))
  · intro x
    have he : ang (shift r q v) (0,x) = deriv q.A x := primitive_ang g.sm_shift x
    rw [he,g.initial_a,(g.ready x).2.2.2.2.2]
    simp only [scale,area,length,primitive_zero,neg_zero,exp_zero,mul_one,
      neg_mul,exp_neg]
    field_simp
    ring
  intro p
  have hh := g.solve
  have he := mix (p := p) g.sm_shift.contDiffAt (Eventually.of_forall g.Tshift)
    ((g.Xscale p).mul (value (q := X) (hh.sm_u (mem_univ _))))
  apply (((hh.Ta (mem_univ _)).mul he).sub ((g.Tscale p).mul (hh.Tz (mem_univ _)))).eq
  unfold ang X
  have := a_pos v p
  field_simp
  ring

end Frame

end
end Tidal.AreaWave
