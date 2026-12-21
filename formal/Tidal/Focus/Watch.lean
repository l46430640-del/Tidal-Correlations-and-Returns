import Tidal.Focus.Interval

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {B : ℝ} {x r w τ : ℝ → ℝ} {v : ℝ → Frame.Vector}

/-- The projected curve and the time shown by an observer's clock. -/
structure Watch (s : Model) (A B : ℝ) (x τ r w : ℝ → ℝ) : Prop where
  position : ContinuousOn x (Icc A B)
  time : ContinuousOn τ (Icc A B)
  motion : ContinuousOn r (Icc A B)
  speed : ContinuousOn w (Icc A B)
  horizontal : ∀ t ∈ Ioo A B, HasDerivAt x (r t) t
  vertical : ∀ t ∈ Ioo A B, HasDerivAt τ (w t) t
  cone : ∀ t ∈ Icc A B, (s.Bx (t,x t)*r t)^2+w t^2 ≤ s.N (t,x t)^2

theorem projection (s : Model) (z : Point) (v : Frame.Vector)
    (ho : v.o = 1) (hw : b^2 ≤ -s.metric z v v) :
    (s.Bx z*v.b)^2+b^2 ≤ s.N z^2 := by
  unfold Model.metric Frame.inner at hw
  rw [show s.eval z v Axis.O = s.N z from (congrArg (s.N z*·) ho).trans (mul_one _),
    show s.eval z v Axis.B = s.Bx z*v.b from rfl] at hw
  nlinarith only [hw,sq_nonneg (s.eval z v Axis.X),sq_nonneg (s.eval z v Axis.Y)]

theorem Watch.normalize (h : Watch s A B x τ r w) (hd : A < B) :
    ∃ v, Clock s A (B-A) (pull hd.le h.position) (fixed (B-A)*pull hd.le h.motion)
      (fixed (B-A)*pull hd.le h.speed) v := by
  let p := fun i : I => (read A B i,x (read A B i))
  let y := fun i : I => (B-A)*r (read A B i)
  refine ⟨fun i => ⟨B-A,-(s.G (p i)*y i),-(s.H (p i)*y i),y i⟩,
    travel_rate hd h.position h.motion h.horizontal,fun _ => rfl,fun _ => rfl,?_⟩
  intro i
  change ((B-A)*w (read A B i))^2 ≤ -s.metric (p i) _ _
  simp only [Model.metric,Frame.inner,Model.eval,neg_add_cancel,mul_zero,add_zero]
  have he : (s.Bx (p i)*r (read A B i))^2+w (read A B i)^2 ≤ s.N (p i)^2 :=
    h.cone _ (between hd.le i)
  unfold y
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (B-A))]

theorem Watch.duration (h : Watch s A B x τ r w) (hd : A < B) {c : ℝ}
    (hc : Collar s A k b c) (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (A,y)) :
    τ B - τ A ≤ (3-gap k b c)/k := by
  obtain ⟨_,ht⟩ := h.normalize hd
  rw [← travel_length hd h.time h.speed h.vertical]
  exact hc.limit hk hm (sub_pos.mpr hd) ht

end
end Tidal.Focus
