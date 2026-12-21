import Tidal.Insertion.Dilation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Pilot Regularity

theorem weight_restore (hm : 0 < m.twist) (g : World) (F : ℝ) (p : Weaver.Point) :
    weight g (restore F m) p = weight (act F g) m p * exp (-F/2) := by
  simp only [weight,restore,show (act F g).twist p = g.twist p from rfl,neg_div,exp_neg]
  field_simp

theorem bias (g : World) (m : Charge) (F : ℝ) (p : Weaver.Point) :
    shifted g (restore F m) p = exp (F/2)*shifted (act F g) m p := by
  simp only [shifted,restore,act]
  rw [mul_sub,show exp (-F/2) = exp (F/2)*exp (-F) by
    rw [← exp_add]; congr 1; ring]
  ring

theorem metric_act (hm : 0 < m.twist) (g : World) (F : ℝ) :
    metric (act F g) m = metric g (restore F m) := by
  have hi : exp (-F/2)*exp (-F/2) = exp (-F) := by rw [← exp_add]; congr 1; ring
  have hj : exp (-F/2)*exp (F/2) = 1 := by rw [← exp_add]; ring_nf; simp
  have hr (p : Weaver.Point) : root (act F g) p = exp (-F/2)*root g p := by
    simp only [root,act,← exp_add]; congr 1; ring
  unfold metric
  congr 1
  · funext p; rw [hr,weight_restore hm]; ring
  · funext p
    rw [weight_restore hm,factor,← hi]
    simp only [restore]; ring
  · funext p
    rw [weight_restore hm,bias,← mul_assoc,mul_assoc _ (exp _) (exp _),hj,mul_one]
  · funext p
    rw [bias]
    change _ = (act F g).density p * exp (2*(act F g).twist p) /
      (m.twist*exp (F/2)) * _
    field_simp

theorem cost (h : Close k E ε (full G) (full g)) (he : 0 ≤ ε) (F : ℝ) :
    Close k E ((1+exp (-F))*ε) (full (act F G)) (full (act F g)) := by
  have hb : ε ≤ (1+exp (-F))*ε := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity)
  rintro x (i|(_|_)) j hj
  · exact (h x (.inl i) j hj).trans hb
  · have heq : trace (full (act F G)) E (.inr false) - trace (full (act F g)) E (.inr false) =
        trace (full G) E (.inr false) - trace (full g) E (.inr false) :=
      funext fun _ => add_sub_add_right_eq_sub _ _ _
    rw [heq]; exact (h x _ j hj).trans hb
  have heq : trace (full (act F G)) E (.inr true) - trace (full (act F g)) E (.inr true) =
      fun x => exp (-F)*((trace (full G) E (.inr true) - trace (full g) E (.inr true)) x) :=
    funext fun _ => (mul_sub ..).symm
  rw [heq,iteratedDeriv_const_mul_field,abs_mul,abs_of_pos (exp_pos _),add_mul]
  exact (mul_le_mul_of_nonneg_left (h x _ j hj) (exp_pos _).le).trans
    (le_add_of_nonneg_left (by positivity))

end
end Tidal.Insertion
