import Tidal.Focus.Slab
import Tidal.Focus.Gain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {c L η q G : ℝ} {x p : V} {i : I}

theorem Collar.bounds (h : Collar s A k b c) (hk : 0 < k) (hd : 0 < d)
    (x p : V) (hi : d*(i:ℝ) ≤ b) :
    k*b*(base s A hd).speed x p i ≤ d ∧
      c*s.N (point A d (i,x i)) ≤ s.D (point A d (i,x i)) := by
  obtain ⟨ha,hc⟩ := h.early _ ⟨le_add_of_nonneg_right (mul_nonneg hd.le i.2.1),
    add_le_add_right hi A⟩ (x i)
  refine ⟨?_,hc⟩
  let q := point A d (i,x i)
  change k*b*(d*s.N q*vertical p i) ≤ d
  have hv := le_trans (le_abs_self _) ((Focus.bounds p).2 i)
  have hm := mul_le_of_le_one_right (s.Npos q).le hv
  have hb := h.length
  change k*b*s.N q ≤ 1 at ha
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ k*b*d by positivity),
    mul_le_mul_of_nonneg_left ha hd.le]

theorem Collar.cost (h : Collar s A k b c) (hk : 0 < k) (hd : 0 < d)
    (x p : V) (hl : 2 ≤ k*(base s A hd).length x (vertical p)) :
    b*gain k c/2 * (base s A hd).length x (vertical p) ≤
    total ((base s A hd).saving (field A d d (logRate s)) d x p) := by
  let S := base s A hd
  let F := field A d d (logRate s)
  have ha (i : I) (hi : d*(i:ℝ) ≤ b) : k*integral (S.speed x p) i ≤ 1 :=
    upper _ hi hd h.length (fun _ hj => (h.bounds hk hd x p hj).1)
  have hb : b < d := by
    by_contra! h₀
    have he := ha 1 (by simpa using h₀)
    change k*S.length x (vertical p) ≤ 1 at he
    change 2 ≤ k*S.length x (vertical p) at hl
    linarith
  let t : I := ⟨b/d,(div_pos h.length hd).le,(div_lt_one hd).mpr hb |>.le⟩
  have ht : d*(t:ℝ) = b := mul_div_cancel₀ _ hd.ne'
  have ho := lower (S.saving F d x p)
    (fun i => (Strip.saving_pos (strict s hd A) x p i).le) t
    (div_pos h.length hd) (a := gain k c*d*S.length x (vertical p)/2)
  calc
    _ = (t:ℝ)*(gain k c*d*S.length x (vertical p)/2) := by rw [← ht]; ring
    _ ≤ _ := by
      apply ho
      intro i hi
      have hh := (mul_lt_mul_of_pos_left hi hd).le.trans_eq ht
      have hu : 1 ≤ k*S.left x p i := by
        change 2 ≤ k*S.length x (vertical p) at hl
        change 1 ≤ k*(S.length x (vertical p)-integral (S.speed x p) i)
        linarith only [ha i hh,hl]
      have hi := price hk h.twist (S.speed_pos x p i) hu
        (lower_cost s A hd x p i h.twist (h.bounds hk hd x p hh).2)
      apply le_trans _ hi
      have hm : S.length x (vertical p)/2 ≤ S.left x p i := by
        change 2 ≤ k*S.length x (vertical p) at hl
        apply le_of_mul_le_mul_left _ hk
        change k*_ ≤ k*(S.length x (vertical p)-integral (S.speed x p) i)
        linarith only [hl,ha i hh]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm (mul_pos (gain_pos hk h.twist) hd).le

end
end Tidal.Focus
