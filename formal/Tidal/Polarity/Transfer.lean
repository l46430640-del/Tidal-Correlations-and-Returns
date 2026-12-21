import Tidal.Polarity.Continuity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
variable {f : Bool × ℝ → ℝ} {C : ℝ}

def Typical (x : ℝ) : Prop :=
  ∀ (g : ℝ → ℝ), Measurable g → ∀ C : ℝ, (∀ t, |g t| ≤ C) →
    (∀ᵐ t ∂gaussMeasure, ContinuousAt g t) →
      Tendsto (fun n => avg gaussMap g n x) atTop (𝓝 (∫ t, g t ∂gaussMeasure))

theorem envelope (f : Bool × ℝ → ℝ) (b : Bool) (x : ℝ) (n m : ℕ) (hm : 0 < m) :
    |avg step (fun p => avg step f n p) m (b,x)-expectation f| ≤
      avg gaussMap (difference f n) m x := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [formula,formula,div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [show (m:ℝ)*expectation f = ∑ _i ∈ Finset.range m, expectation f by simp,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [iteration,difference]
  cases side b (offset x i)
  · exact le_max_left ..
  exact le_max_right ..

/-- Genericity for the Gauss map alone suffices. This includes both
initial signs and all observers of one and the same solution. -/
theorem Typical.transfer (hx : Typical x) (hm : Measurable f)
    (hf : ∀ p, |f p| ≤ C) (hr : Regular f) (b : Bool) :
    Tendsto (fun n => avg step f n (b,x)) atTop (𝓝 (expectation f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk,h0⟩ := ((small hm hf).eventually (gt_mem_nhds (half_pos hε)) |>.and
    (eventually_gt_atTop (0:ℕ))).exists
  have h := hx _ (measurable_difference hm k) _ (fun y => diff_le hf y k) (hr.diff k)
  have ha := (smooth (T := step) hf (b,x) h0.ne').abs
  rw [abs_zero] at ha
  filter_upwards [ha.eventually_lt_const (half_pos hε),h.eventually_lt_const hk,
    eventually_gt_atTop (0:ℕ)] with m h₁ h₂ hm'
  rw [Real.dist_eq]
  refine (abs_sub_le _ (avg step (fun p => avg step f k p) m (b,x)) _).trans_lt ?_
  rw [abs_sub_comm (avg step f m (b,x))]
  exact (add_lt_add h₁ ((envelope _ _ _ _ _ hm').trans_lt h₂)).trans_eq (add_halves ε)

end
end Tidal.Polarity
