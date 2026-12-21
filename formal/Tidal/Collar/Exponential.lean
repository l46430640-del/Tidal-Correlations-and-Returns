import Tidal.Collar.Stitch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Real

theorem Sized.major (h : Sized b d k f) (hg : On b (fun i x => ContDiffAt ℝ ∞ (g i) x))
    (he : On b (fun i x => |g i x| ≤ |f i x|)) : Sized b d 0 g := by
  obtain ⟨p,hp⟩ := h.bound
  exact Sized.of_value hg (power_bound b.s p)
    ((hp.and he).mono fun _ hi x hx => (hi.2 x hx).trans (hi.1 x hx).value)

theorem Close.down (h : Close b d (k+1) f g) :
    Close b d k (fun i => D (b.w i) (f i)) (fun i => D (b.w i) (g i)) := by
  refine ⟨h.ref.down,h.diff.down.congr ?_⟩
  refine (h.test.smooth.and h.ref.smooth).mono fun _ hi x hx => ?_
  filter_upwards [near_diff (hi.1 x hx),near_diff (hi.2 x hx)] with y hy hz
  simp only [Pi.sub_apply,D,deriv_sub hy hz,mul_sub]

theorem Close.up (h : Close b d 0 f g)
    (he : Close b d k (fun i => D (b.w i) (f i)) (fun i => D (b.w i) (g i))) :
    Close b d (k+1) f g := by
  refine ⟨h.ref.up he.ref,h.diff.up (he.diff.congr ?_)⟩
  refine (h.test.smooth.and h.ref.smooth).mono fun _ hi x hx => ?_
  filter_upwards [near_diff (hi.1 x hx),near_diff (hi.2 x hx)] with y hy hz
  simp only [Pi.sub_apply,D,deriv_sub hy hz,mul_sub]

theorem Dexp (h : Sized b 0 k f) :
    On b (fun i x => D (b.w i) (fun t => exp (f i t)) =ᶠ[𝓝 x]
      (fun t => exp (f i t)) * D (b.w i) (f i)) := by
  refine h.smooth.mono fun _ hi x hx => ?_
  filter_upwards [near_diff (hi x hx)] with y hy
  simp only [Pi.mul_apply,D,deriv_exp hy]
  ring

theorem exp_change (h : Close b d k f g) (hd : 0 < d)
    (hg : On b (fun i x => g i x ≤ 0)) :
    Close b d k (fun i x => exp (f i x)) (fun i x => exp (g i x)) := by
  have ht : Close b d 0 (fun i x => exp (f i x)) (fun i x => exp (g i x)) := by
    refine ⟨Sized.of_value (h.ref.smooth.mono fun _ hi x hx => (hi _ hx).exp)
      (Bounds.Bounded.const b.s 1) ?_,(h.diff.scale 2).major ?_ ?_⟩
    · refine hg.mono fun i hi x hx => ?_
      simp only [pow_zero,mul_one,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (hi x hx)
    · exact (h.test.smooth.and h.ref.smooth).mono fun _ hi x hx =>
        (hi.1 x hx).exp.sub (hi.2 x hx).exp
    · refine (hg.and (h.diff.small hd 0)).mono fun i hi x hx => ?_
      have hp := hi.2 x hx
      simp only [Pi.sub_apply,Scale.zero] at hp
      simp only [Pi.sub_apply]
      rw [show exp (f i x) - exp (g i x) = (exp (f i x - g i x)-1)*exp (g i x) by
        rw [sub_mul,one_mul,← exp_add,sub_add_cancel],abs_mul,abs_of_pos (exp_pos _),
        abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (hi.1 x hx))).trans
        (Real.abs_exp_sub_one_le hp)
  induction k with
  | zero => exact ht
  | succ k ih =>
    exact ht.up (((ih (h.lower k.le_succ)).mul h.down).congr (Dexp h.test) (Dexp h.ref))

end
end Tidal.Collar
