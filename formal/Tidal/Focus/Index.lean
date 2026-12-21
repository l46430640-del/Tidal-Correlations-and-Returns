import Tidal.Focus.Second
import Tidal.Focus.Curvature

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

theorem Longest.test (h : s.Longest x p) (f y : V)
    (hy : Rate y (s.tilt x (lateral p)*y+s.N.onPath x*(vertical p*f))) :
    ∃ z, s.B.onPath x*z = y ∧ total (s.index x p f z) ≤ 0 := by
  let U := turn (lateral p) (vertical p) f
  let W := rest (lateral p) (vertical p) f
  have ha : U 0 = lateral p := turn_zero ..
  have hb : W 0 = vertical p := rest_zero ..
  let e := y 0/s.B (0,x 0)
  obtain ⟨X,hX⟩ := vary (s := s) (x := x) (U := U)
    (by rw [ha]; exact h.trip.travel) (smooth_turn ..) e
  have hu (l) : HasDerivAt U (W l*f) l := (laws ..).1
  have hw (l) : HasDerivAt W (-(U l*f)) l := (laws ..).2
  have ht := hX.shifted (Y := fun l => W l*f) (.of_forall hu) |>.self_of_nhds
  rw [hX.initial,ha,hb] at ht
  have he : s.shift X 0 = y := unique ht.1 hy (ht.2.trans (mul_div_cancel₀ _ (s.width _).ne'))
  refine ⟨deriv X 0,by rw [shift,hX.initial] at he; exact he,?_⟩
  have hp : s.Adjoint x (U 0) (W 0) p := by rw [ha,hb]; exact h.law
  have hd := hX.action (Y := fun l => W l*f) (Z := fun l => -(U l*f))
    (.of_forall hu) (.of_forall hw) hp
  simp only [h.start,zero_mul,zero_add] at hd
  apply nonpositive hd _ (total_rate (hX.quadratic (hu 0) (hw 0) ha hb))
  filter_upwards [hX.travel] with l hl
  change s.length (X l) (W l) ≤ s.length (X 0) (W 0)
  rw [hX.initial,hb]
  apply h.dominates (X l) (U l) (W l) ⟨?_,hl.1⟩
  intro i
  exact (preserve _ _ _ _ _).trans_le (unit _ _).le

end Strip

end
end Tidal.Focus
