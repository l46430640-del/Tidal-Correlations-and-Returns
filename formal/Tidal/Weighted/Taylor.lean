import Tidal.Weighted.Jet
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology Metric
namespace Tidal.Weighted
noncomputable section
open scoped NNReal

open Takeoff
open scoped ContDiff ENat
variable {w x A B C : ℝ} {k l i : ℕ} {f g : ℝ → ℝ}

@[simp] theorem unit (f : ℝ → ℝ) : D 1 f = deriv f := by ext; simp [D]

@[simp] theorem one (i : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    jet 1 i f x = iteratedDeriv i f x := by simp [jet]

theorem Control.ordinary (h : Control 1 (k+1) x f B) :
    Control 1 k x (deriv f) B := by simpa using h.down

theorem Control.shrink (h : Control 1 k x f B) (hw : |w| ≤ 1) :
    Control w k x f B := by
  refine ⟨h.smooth,fun i hi => ?_⟩
  have hh := h.bounds i hi
  rw [one] at hh
  rw [jet,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hw)).trans hh

theorem Control.derivative (hw : 0 < w) (h : Control w (k+1) x f B) :
    Control w k x (deriv f) (B/w) := by
  have he := h.down.scale w⁻¹
  have hi : (fun y => w⁻¹ * D w f y) = deriv f := by
    funext y; rw [D,inv_mul_cancel_left₀ hw.ne']
  rwa [hi,abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div] at he

theorem mvt (hw : |x| ≤ w) (ha : ∀ t, |t| ≤ w → DifferentiableAt ℝ f t)
    (hb : ∀ t, |t| ≤ w → |deriv f t| ≤ B) : |f x - f 0| ≤ B*w := by
  have hp := (abs_nonneg _).trans hw
  have ht : (0:ℝ) ∈ Icc (-w) w := abs_le.mp (by simpa)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t h => ha t (abs_le.mpr h))
    (fun t h => show ‖deriv f t‖ ≤ B by rw [Real.norm_eq_abs]; exact hb t (abs_le.mpr h))
    (convex_Icc (-w) w) ht (abs_le.mp hw)
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left hw ((abs_nonneg _).trans (hb x hw)))

/-- Taylor estimate in the weighted norm. Gaining w at each
integration pays for all lower derivatives at once. -/
theorem taylor (h : ∀ t, |t| ≤ w → Control 1 k t f B)
    (hz : ∀ i < k, iteratedDeriv i f 0 = 0) :
    ∀ t, |t| ≤ w → Control w k t f (B*w^k) := by
  induction k generalizing f with
  | zero =>
    intro t ht
    refine ⟨(h _ ht).smooth,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,zero,pow_zero,mul_one]; exact (h _ ht).value
  | succ k ih =>
    have hd := ih (f := deriv f) (fun t ht => (h t ht).ordinary) (fun i hi => by
      rw [← iteratedDeriv_succ']; exact hz (i+1) (Nat.succ_lt_succ hi))
    intro t ht
    refine Control.up (h _ ht).smooth ?_ ?_
    · have he := mvt ht (fun _ hs => (h _ hs).smooth.differentiableAt (by simp))
        (fun _ hs => (hd _ hs).value)
      have hf : f 0 = 0 := by simpa using hz 0 (Nat.succ_pos _)
      rw [hf,sub_zero] at he
      rwa [pow_succ,← mul_assoc]
    · have he := (hd t ht).scale w
      rwa [abs_of_nonneg ((abs_nonneg _).trans ht),mul_comm w, mul_assoc,← pow_succ] at he

theorem contact (h : ∀ t, |t| ≤ w → Control 1 k t f A)
    (hg : ∀ t, |t| ≤ w → Control 1 k t g B) (he : Agree 0 k f g) :
    ∀ t, |t| ≤ w → Control w k t (f-g) ((A+B)*w^k) := by
  apply taylor (fun t ht => (h t ht).sub (hg t ht))
  intro i hi
  rw [iteratedDeriv_sub (grade he.left i) (grade he.right i),he.equal i hi,sub_self]

end
end Tidal.Weighted
