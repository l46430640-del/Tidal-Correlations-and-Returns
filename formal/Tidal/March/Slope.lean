import Tidal.March.Jets

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Difference quotients use signed steps, so the same spatial
stencil works on either side of the initial slice. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {h B : ℝ}

def sec (h : ℝ) (f : ℝ → E) := h⁻¹ • ((fun x => f (x+h)) - f)

theorem sec_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (sec h f) :=
  contDiff_const.smul ((hf.comp (contDiff_id.add contDiff_const)).sub hf)

theorem grade (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) : ContDiffAt ℝ k f x :=
  hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem sec_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x h : ℝ) :
    iteratedDeriv k (sec h f) x = sec h (iteratedDeriv k f) x := by
  have hg : ContDiff ℝ ∞ (fun x => f (x+h)) := hf.comp (contDiff_id.add contDiff_const)
  rw [sec,iteratedDeriv_const_smul (grade (f := (fun x => f (x+h))-f) (hg.sub hf) k x),
    iteratedDeriv_sub (grade hg k x) (grade hf k x),iteratedDeriv_comp_add_const]
  rfl

theorem osc (hf : ContDiff ℝ ∞ f) {k : ℕ} (hb : ∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ B)
    (x y : ℝ) :
    ‖iteratedDeriv k f y - iteratedDeriv k f x‖ ≤ B*|y-x| := by
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (next hf k z).hasDerivWithinAt) (fun z _ => hb z) trivial trivial

theorem sec_bound (hf : ContDiff ℝ ∞ f) {k : ℕ} (hb : ∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ B)
    (x : ℝ) (hh : h ≠ 0) : ‖iteratedDeriv k (sec h f) x‖ ≤ B := by
  rw [sec_eq hf,sec,Pi.smul_apply,Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hh),mul_comm]
  simpa using osc hf hb x (x+h)

theorem taylor (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (hb : ∀ x, ‖iteratedDeriv (k+2) f x‖ ≤ B) (x y : ℝ) :
    ‖iteratedDeriv k f y - iteratedDeriv k f x - (y-x) • iteratedDeriv (k+1) f x‖ ≤
      B*|y-x| * |y-x| := by
  let s := Metric.closedBall x |y-x|
  have hy : y ∈ s := by simp [s,Real.dist_eq]
  have hx : x ∈ s := Metric.mem_closedBall_self (abs_nonneg _)
  have h z := ((next hf k z).sub
    (((hasDerivAt_id' z).sub_const x).smul_const (iteratedDeriv (k+1) f x)))
  have hd (z) (hz : z ∈ s) :
      ‖iteratedDeriv (k+1) f z - (1:ℝ) • iteratedDeriv (k+1) f x‖ ≤ B*|y-x| := by
    rw [one_smul]
    exact (osc hf hb x z).trans (mul_le_mul_of_nonneg_left
      (show |z-x| ≤ |y-x| from hz) ((norm_nonneg _).trans (hb x)))
  have he := (convex_closedBall x |y-x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h z).hasDerivWithinAt) hd hx hy
  simpa [sub_right_comm,Real.norm_eq_abs] using he

theorem sec_error (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (hb : ∀ x, ‖iteratedDeriv (k+2) f x‖ ≤ B) (x : ℝ) (hh : h ≠ 0) :
    ‖iteratedDeriv k (sec h f) x - iteratedDeriv (k+1) f x‖ ≤ B*|h| := by
  have he := taylor hf hb x (x+h)
  rw [add_sub_cancel_left] at he
  rw [sec_eq hf,sec,Pi.smul_apply,Pi.sub_apply,← inv_smul_smul₀ hh (iteratedDeriv (k+1) f x),
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hh),
    mul_comm |h|]
  exact he

end
end Tidal.March
