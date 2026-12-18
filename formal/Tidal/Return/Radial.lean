import Tidal.Return.ArcEstimate
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
An explicit one-turn theorem starting at the radial equations, in time
lambda (dT = n dlambda). R denotes omega times the orbit area.
-/

namespace Tidal.Turn
noncomputable section
open Set

def H (R s p n φ : ℝ → ℝ) (t : ℝ) :=
  n t + (p t ^ 2 + (R t * Real.sinh (s t))^2 + φ t)/(4*n t)

structure RadialAt (R s p n φ : ℝ → ℝ) (t : ℝ) : Prop where
  area : 0 < R t
  lapse : 0 < n t
  twist : 0 < φ t
  hR : HasDerivAt R (-n t*R t) t
  hs : HasDerivAt s (p t) t
  hp : HasDerivAt p (-(R t)^2*Real.sinh (s t)*Real.cosh (s t)) t
  hn : HasDerivAt n (-(φ t)/2) t
  hφ : HasDerivAt φ ((4*n t - 2*H R s p n φ t)*φ t) t

def upper (R s : ℝ → ℝ) (t : ℝ) := R t / 2 * Real.exp (s t)
def lower (R s : ℝ → ℝ) (t : ℝ) := R t / 2 * Real.exp (-s t)

variable {R s p n φ : ℝ → ℝ} {a b t : ℝ}

theorem radial_state (h : RadialAt R s p n φ t) (hs : 0 ≤ s t) :
    StateAt p (upper R s) (lower R s) n (fun x => Real.sqrt (φ x))
      (fun x => H R s p n φ x - p x / 2) t := by
  let A := upper R s
  let C := lower R s
  let E := energy p A C
  have ha := h.area
  have hn := h.lapse
  have hf := h.twist
  have hp : HasDerivAt p ((C t)^2-(A t)^2) t := by
    convert h.hp using 1
    simp only [A, C, lower, upper, Real.sinh_eq, Real.cosh_eq]
    ring
  have hA : HasDerivAt A ((p t-n t)*A t) t := by
    convert (h.hR.div_const 2).mul h.hs.exp using 1
    all_goals first | rfl | (unfold A upper; ring)
  have hC : HasDerivAt C ((-p t-n t)*C t) t := by
    convert (h.hR.div_const 2).mul h.hs.neg.exp using 1
    all_goals first | rfl | (simp only [C, lower, Pi.neg_apply]; ring)
  have hE : HasDerivAt E (-2*n t*(A t-C t)^2) t := raw_energy_deriv hp hA hC
  have hH (x : ℝ) : H R s p n φ x = n x + (E x+φ x)/(4*n x) := by
    have eq : R x*Real.sinh (s x) = A x - C x := by rw [Real.sinh_eq]; unfold A C upper lower; ring
    rw [H, eq]; rfl
  have hh : HasDerivAt (H R s p n φ) (-(A t-C t)^2/2) t := by
    rw [funext hH]
    have dh := h.hn.add ((hE.add h.hφ).div (h.hn.const_mul 4) (by positivity))
    convert dh using 1
    all_goals first | rfl | (simp only [Pi.add_apply, hH]; field_simp; ring)
  have ht : 0 < C t := by unfold C lower; positivity
  have hu : C t ≤ A t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -s t ≤ s t)) (by positivity)
  have he := Real.sq_sqrt hf.le
  refine {
    hp := hp, ha := hA, hc := hC, cpos := ht, npos := hn, wall := ⟨ht.le, hu⟩
    hn := ?_, hf := ?_, hg := ?_, twist := Real.sqrt_pos.mpr hf, constraint := ?_ }
  · rw [he]
    exact h.hn
  · have hsqrt := Real.sqrt_pos.mpr hf
    convert h.hφ.sqrt hf.ne' using 1
    field_simp
    linarith [congrArg (fun x => x*(4*n t-2*H R s p n φ t)) he]
  · convert hh.sub (hp.div_const 2) using 1
    all_goals first | rfl | (unfold A C; ring)
  · change 4*n t*(H R s p n φ t - p t/2 + p t/2 - n t) = E t + Real.sqrt (φ t)^2
    rw [he, hH, sub_add_cancel, add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]

theorem positive_turn (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, RadialAt R s p n φ t)
    (hs : ∀ t ∈ Icc a b, 0 ≤ s t)
    (ha : s a = 0) (hb : s b = 0) (hv : 0 < p a) (hw : p b < 0)
    (hd : 1 ≤ (p a / R a)^2) :
    Result (H R s p n φ a) (H R s p n φ b) (p a) (-p b) ((p a / R a)^2) := by
  have hr := (h a (left_mem_Icc.mpr hab)).area
  have hj : 4*(p a / R a)^2 * (upper R s a)^2 = p a ^ 2 := by
    rw [upper, ha, Real.exp_zero]
    field_simp
    ring
  have hh := arc_estimate hab (fun t ht => radial_state (h t ht) (hs t ht))
    (by simp [upper, lower, ha]) (by simp [upper, lower, hb]) rfl (neg_neg (p b)).symm
    hv (neg_pos.mpr hw) hd hj
  simpa [sub_eq_add_neg, neg_div] using hh

theorem reflect (h : RadialAt R s p n φ t) : RadialAt R (-s) (-p) n φ t := by
  refine ⟨h.area, h.lapse, h.twist, h.hR, h.hs.neg, ?_, h.hn, ?_⟩
  · simpa [Real.sinh_neg, Real.cosh_neg] using h.hp.neg
  · simpa [H, Real.sinh_neg] using h.hφ

/-- Both orientations, with no prescribed order of internal events. -/
theorem one_turn (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, RadialAt R s p n φ t)
    (hs : ∀ t ∈ Icc a b, 0 ≤ p a * s t)
    (ha : s a = 0) (hb : s b = 0) (hsign : p a * p b < 0)
    (hd : 1 ≤ (|p a| / R a)^2) :
    Result (H R s p n φ a) (H R s p n φ b) |p a| |p b| ((|p a| / R a)^2) := by
  rcases mul_neg_iff.mp hsign with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · rw [abs_of_pos hv] at hd ⊢
    rw [abs_of_neg hw]
    exact positive_turn hab h (fun t ht => nonneg_of_mul_nonneg_right (hs t ht) hv) ha hb hv hw hd
  · rw [abs_of_neg hv] at hd ⊢
    rw [abs_of_pos hw]
    have hr := positive_turn hab (fun t ht => reflect (h t ht))
      (fun t ht => nonneg_of_mul_nonneg_right
        (by simpa using hs t ht : 0 ≤ (-p a)*(-s t)) (neg_pos.mpr hv))
      (by simp [ha]) (by simp [hb]) (neg_pos.mpr hv) (neg_neg_of_pos hw) hd
    simpa [H, Real.sinh_neg] using hr

end
end Tidal.Turn
