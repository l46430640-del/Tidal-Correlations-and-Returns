import Tidal.Collar.Exponential

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Real

theorem log_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ |x-y| * (x⁻¹+y⁻¹) := by
  rw [← log_div hx.ne' hy.ne']
  apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [show x/y - 1 = (x-y)*y⁻¹ by field_simp]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_left (by positivity))
    (by positivity) (abs_nonneg _)

theorem log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log x - log y| ≤ |(x-y)*(x⁻¹+y⁻¹)| := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < x⁻¹+y⁻¹)]
  refine abs_le.mpr ⟨neg_le.mp ?_,log_lower hx hy⟩
  rw [neg_sub,abs_sub_comm,add_comm]; exact log_lower hy hx

theorem log_change (h : Close b d k f g) (hd : 0 < d) (hg : Positive b g) :
    Sized b d k ((fun i x => log (f i x)) - (fun i x => log (g i x))) := by
  have hf := hg.keep hd h.diff
  have hi := h.inv hd hg.apart
  have ha := (h.ref.smooth.and h.test.smooth).and (hg.pos.and hf.pos)
  have ht : Sized b d 0 ((fun i x => log (f i x)) - (fun i x => log (g i x))) := by
    refine (h.diff.mul_zero (hi.test.add hi.ref)).major ?_ ?_
    · exact ha.mono fun _ hy x hx =>
        ((hy.1.2 x hx).log (hy.2.2 x hx).ne').sub ((hy.1.1 x hx).log (hy.2.1 x hx).ne')
    · exact ha.mono fun _ hy x hx => log_bound (hy.2.2 x hx) (hy.2.1 x hx)
  cases k with
  | zero => exact ht
  | succ k =>
    apply ht.up
    apply (h.down.mul (hi.lower k.le_succ)).diff.congr
    refine ha.mono fun _ hy x hx => ?_
    filter_upwards [near_diff (hy.1.1 x hx),near_diff (hy.1.2 x hx),
      (hy.1.1 x hx).continuousAt.eventually_ne (hy.2.1 x hx).ne',
      (hy.1.2 x hx).continuousAt.eventually_ne (hy.2.2 x hx).ne'] with y h₁ h₂ h₃ h₄
    simp only [D,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,
      deriv_sub (h₂.log h₄) (h₁.log h₃),deriv.log h₁ h₃,deriv.log h₂ h₄,div_eq_mul_inv]
    ring

end
end Tidal.Collar
