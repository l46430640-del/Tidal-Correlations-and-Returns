import Tidal.Landing.Limits
import Tidal.Takeoff.Departure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}
open Bounds
variable {s : Bounds.Scale ℕ}

def scale (h : Tendsto x atTop atTop) : Bounds.Scale ℕ :=
  ⟨atTop,fun i => log (x i),tendsto_log_atTop.comp h⟩

theorem unit (h : Tendsto x atTop atTop) (hx : 0 < x i) :
    (scale h).size 1 i = x i := by simp [scale,Bounds.Scale.size,exp_log hx]

theorem power (h : Tendsto x atTop atTop) :
    Bounds.Bounded (scale h) x := by
  refine ⟨1,?_⟩
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [Real.norm_eq_abs,abs_of_pos hi,unit h hi]

theorem late (h : Tendsto x atTop atTop) (κ : ℝ) :
    Late (scale h) (fun i => x i + κ) := by
  refine ⟨tendsto_atTop_add_const_right _ κ h,fun ε hε => ?_⟩
  filter_upwards [h.eventually (dominates (half_pos hε) 1 1),
    h.eventually (eventually_ge_atTop (-2*κ)),h.eventually (eventually_gt_atTop 0)]
    with i hi hk hp
  rw [one_mul,pow_one] at hi
  exact ((log_le_iff_le_exp hp).mpr hi.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hk hε.le])

theorem log_upper (h : Tendsto x atTop atTop) (ha : Away (scale h) y)
    (hy : ∀ᶠ i in atTop, 0 < y i ∧ y i ≤ 1) :
    Bounds.Bounded (scale h) (fun i => log (y i)) ∧
    ∀ K > 0, ∀ᶠ i in atTop, -log (y i) ≤ K * (x i + κ) := by
  obtain ⟨l,hl⟩ := ha
  have he : ∀ᶠ i in atTop, |log (y i)| ≤ -l * (scale h).log i := by
    filter_upwards [hl,hy] with i hi hp
    rw [Real.norm_eq_abs,abs_of_pos hp.1] at hi
    rw [abs_of_nonpos (log_nonpos hp.1.le hp.2),neg_mul,neg_le_neg_iff]
    exact (le_log_iff_exp_le hp.1).mpr hi
  refine ⟨((Bounds.Bounded.const (scale h) (-l)).mul (power h)).mono ?_,fun K hK => ?_⟩
  · filter_upwards [he,h.eventually (eventually_ge_atTop 1)] with i hi hp
    have hh : 0 < x i := zero_lt_one.trans_le hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    change _ ≤ -l * log (x i) at hi
    exact hi.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (log_nonneg hp)).trans
      (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hh]) (abs_nonneg _)))
  · filter_upwards [he,(late h κ).power (-l) hK] with i hi hp
    exact (neg_le_abs _).trans (hi.trans hp)

namespace Series
variable (h : Series a j C r) (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (y l))
include h hp

theorem reaches : Tendsto (fun l => a.o.T (y l)) atTop atTop :=
  tendsto_atTop_mono' _ (hp.mono fun _ hl => a.o.T_le (a.starts _) hl.mem.1) h.time

theorem upper : ∀ᶠ l in atTop, 0 < a.o.n (y l) ∧ a.o.n (y l) ≤ 1 := by
  filter_upwards [hp] with l hl
  exact ⟨a.o.npos hl.active,(a.o.n_lt hl.active).le.trans
    ((a.o.h_le (a.starts (j l)) hl.mem.1).trans (h.late.h_le _))⟩

theorem lower : Away (scale (h.reaches hp)) (fun l => a.o.n (y l)) := by
  let s := scale (h.reaches hp)
  have hv : Away s (fun l => a.v (j l)) := by
    refine ⟨-(1+1),?_⟩
    filter_upwards [hp] with l hl
    have ht : a.T (j l) ≤ a.o.T (y l) := a.o.T_le (a.starts _) hl.mem.1
    have ht' : 0 < a.T (j l) := by linarith only [(h.late.sizes (j l)).1]
    have hy := ht'.trans_le ht
    rw [Bounds.Scale.neg,Bounds.Scale.plus,unit _ hy,Real.norm_eq_abs,abs_of_pos (a.vpos _),
      inv_eq_one_div,div_le_iff₀ (by positivity)]
    exact (h.late.speed _).trans (by rw [← sq]; gcongr; exact (a.vpos _).le)
  have hn : Away s (fun l => 2*a.o.n (y l)/a.v (j l)) := by
    refine (Away.const s (half_pos h.pos).ne').mono ?_
    filter_upwards [(h.density hp).eventually (lt_mem_nhds (half_lt_self h.pos))] with l hl
    rw [Real.norm_eq_abs,abs_of_pos (half_pos h.pos),Real.norm_eq_abs]
    exact hl.le.trans (le_abs_self _)
  refine ((hn.mul hv).div (Bounds.Bounded.const s 2)
    (.of_forall fun _ => two_ne_zero)).congr ?_
  filter_upwards with l
  rw [div_mul_cancel₀ _ (a.vpos _).ne',mul_div_cancel_left₀ _ two_ne_zero]

end Series

end
end Tidal.Landing
