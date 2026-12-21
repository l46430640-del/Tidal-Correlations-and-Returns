import Tidal.Collar.Close
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Real
variable {δ w x : ℝ}

def cut (δ x : ℝ) := smoothTransition ((1 - x^2 - δ/3)/(δ/3))
def collar (δ w : ℝ) (x : ℝ) := cut δ (w⁻¹*x)

theorem cut_smooth (δ : ℝ) : ContDiff ℝ ∞ (cut δ) := by unfold cut; fun_prop

theorem collar_smooth (δ w : ℝ) : ContDiff ℝ ∞ (collar δ w) :=
  (cut_smooth δ).comp (by fun_prop : ContDiff ℝ ∞ (fun x => w⁻¹*x))

theorem core (hd : 0 < δ) (hw : 0 < w) (hx : |x| ≤ (1-δ)*w) :
    collar δ w =ᶠ[𝓝 x] fun _ => 1 := by
  have hh : |w⁻¹*x| ≤ 1-δ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div,div_le_iff₀ hw]
    exact hx
  have he : 2*δ/3 < 1-(w⁻¹*x)^2 := by
    have hu : (w⁻¹*x)^2 ≤ |w⁻¹*x| := by
      rw [← sq_abs]; exact pow_le_of_le_one (abs_nonneg _) (by linarith) (by decide)
    linarith
  have hc : Continuous (fun x => 1-(w⁻¹*x)^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with y hy
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  change 2*δ/3 < 1-(w⁻¹*y)^2 at hy
  linarith

theorem edge (hd : 0 < δ) (hw : 0 < w) (hx : w ≤ |x|) :
    collar δ w =ᶠ[𝓝 x] fun _ => 0 := by
  have hh : 1 ≤ |w⁻¹*x| := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div,le_div_iff₀ hw,one_mul]; exact hx
  have he : 1-(w⁻¹*x)^2 < δ/3 := by
    have hu : 1 ≤ (w⁻¹*x)^2 := by rw [← sq_abs]; exact one_le_pow₀ hh
    linarith
  have hc : Continuous (fun x => 1-(w⁻¹*x)^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with y hy
  apply smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hy)) (by positivity)

theorem cut_bound (δ : ℝ) (k : ℕ) : ∃ C, ∀ i ≤ k, ∀ x ∈ Icc (-1:ℝ) 1,
    |iteratedDeriv i (cut δ) x| ≤ C := by
  have hd (i : ℕ) := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((cut_smooth δ).continuous_iteratedDeriv i (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  induction k with
  | zero =>
    obtain ⟨C,h⟩ := hd 0
    exact ⟨_,fun i hi x hx => by rw [Nat.eq_zero_of_le_zero hi,← Real.norm_eq_abs]; exact h x hx⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨B,hB⟩ := hd (k+1)
    refine ⟨max C B,fun i hi x hx => ?_⟩
    rcases hi.eq_or_lt with h|h
    · subst i; rw [← Real.norm_eq_abs]; exact (hB x hx).trans (le_max_right _ _)
    exact (hC i (by omega) x hx).trans (le_max_left _ _)

theorem rescale (δ : ℝ) (b : Window α) (k : ℕ) :
    Sized b 0 k (fun i => collar δ (b.w i)) := by
  obtain ⟨C,hC⟩ := cut_bound δ k
  refine ⟨_,Bounds.Bounded.const _ C,.of_forall fun i x hx =>
    ⟨(collar_smooth _ _).contDiffAt,fun j hj => ?_⟩⟩
  have hw := b.pos i
  have ht : |(b.w i)⁻¹*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div,div_le_iff₀ hw,one_mul]; exact hx
  unfold jet collar
  have hf := (cut_smooth δ).of_le (show (j:WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_comp_const_mul hf,← mul_assoc,← mul_pow,mul_inv_cancel₀ hw.ne',
    one_pow,one_mul,pow_zero,mul_one]
  exact hC _ hj _ (abs_le.mp ht)

end
end Tidal.Collar
