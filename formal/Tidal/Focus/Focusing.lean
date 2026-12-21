import Tidal.Focus.Proper
import Tidal.Focus.Prefix

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {c L η q G : ℝ} {x p : V} {i : I}

def gap (k b c : ℝ) := min 1 (b*gain k c/2)

theorem gap_pos (h : Collar s A k b c) (hk : 0 < k) : 0 < gap k b c :=
  lt_min one_pos (half_pos (mul_pos h.length (gain_pos hk h.twist)))

/-- A fixed positive gap from the focusing bound, using only the initial
collar. It works up to arbitrarily small area and for accelerated motion. -/
theorem Collar.limit (h : Collar s A k b c) (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (A,y))
    (hd : 0 < d) {r w : V} {v : I → Frame.Vector} (ht : Clock s A d x r w v) :
    total w ≤ (3-gap k b c)/k := by
  obtain ⟨x',p',h₀⟩ := Strip.longest (periodic s hd A)
  obtain ⟨u,v,hs,he⟩ := ht.trip hd
  rw [← he]
  apply (h₀.dominates x u v hs).trans
  rw [le_div_iff₀ hk]
  let S := base s A hd
  let w₀ := S.length x' (vertical p')
  have hp : 0 < w₀ := S.duration ..
  rcases le_total (k*w₀) 2 with hl|hl
  · have hh : gap k b c ≤ 1 := min_le_left ..
    change w₀*k ≤ _
    linarith only [hl,hh]
  have hh := h₀.estimate (lapse_rate s hd A) d
  rw [initial] at hh
  have ha := h.cost hk hd x' p' hl
  apply le_of_mul_le_mul_left _ hp
  have hi : gap k b c ≤ b*gain k c/2 := min_le_right ..
  change w₀*(w₀*k) ≤ w₀*(3-gap k b c)
  change s.theta (A,x' 0)*w₀^2 + _ ≤ 3*w₀ at hh
  change _*w₀ ≤ _ at ha
  linarith only [hh,ha,mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_right (hm (x' 0)) (sq_nonneg w₀)]

theorem focusing (s : Model) (A : ℝ) :
    ∃ z ∈ Icc 0 s.P, (∀ y, s.theta (A,z) ≤ s.theta (A,y)) ∧
      ∃ B < 3/s.theta (A,z), ∀ d > (0:ℝ), ∀ x r w v, Clock s A d x r w v → total w ≤ B := by
  obtain ⟨z,hz,hk,hm⟩ := minimum s A
  obtain ⟨b,c,hc⟩ := collar s A hk
  exact ⟨z,hz,hm,_,(div_lt_div_of_pos_right (sub_lt_self _ (gap_pos hc hk)) hk),
    fun _ hd _ _ _ _ ht => hc.limit hk hm hd ht⟩

end
end Tidal.Focus
