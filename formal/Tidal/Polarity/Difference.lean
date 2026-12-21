import Tidal.Polarity.Block
import Tidal.Polarity.Invariant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
variable {f : Bool × ℝ → ℝ} {C : ℝ}

theorem both {P : Bool × ℝ → Prop} (h : ∀ᵐ p ∂law, P p) (b : Bool) :
    ∀ᵐ x ∂gaussMeasure, P (b,x) := by
  rw [law,Measure.ae_ennreal_smul_measure_iff (by simp),ae_add_measure_iff] at h
  cases b
  · exact ae_of_ae_map measurable_prodMk_left.aemeasurable h.1
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable h.2

def expectation (f : Bool × ℝ → ℝ) := ∫ p, f p ∂law

def difference (f : Bool × ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  max |avg step f n (false,x)-expectation f| |avg step f n (true,x)-expectation f|

theorem measurable_difference (hm : Measurable f) (n : ℕ) : Measurable (difference f n) := by
  have hs (b : Bool) : Measurable (fun x => avg step f n (b,x)) := by
    simp only [formula]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      hm.comp ((meas.iterate i).comp measurable_prodMk_left)).div_const _
  exact ((hs false).sub_const (expectation f)).norm.max ((hs true).sub_const (expectation f)).norm

theorem diff_le (hf : ∀ p, |f p| ≤ C) (x : ℝ) (n : ℕ) :
    |difference f n x| ≤ C+|expectation f| := by
  have hh (b : Bool) := (abs_sub _ _).trans
    (add_le_add_left (bound (T := step) hf (b,x) n) |expectation f|)
  rw [difference,abs_of_nonneg ((abs_nonneg _).trans (le_max_left ..))]
  exact max_le (hh false) (hh true)

theorem lift (hm : Measurable f) (hf : ∀ p, |f p| ≤ C) (b : Bool) :
    ∀ᵐ x ∂gaussMeasure, Tendsto (fun n => avg step f n (b,x)) atTop (𝓝 (expectation f)) :=
  both (pointwise _ _ inferInstance _ ergodic f
    ((integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun p => hf p))) b

theorem small (hm : Measurable f) (hf : ∀ p, |f p| ≤ C) :
    Tendsto (fun n => ∫ x, difference f n x ∂gaussMeasure) atTop (𝓝 0) := by
  have hd : ∀ᵐ x ∂gaussMeasure, Tendsto (fun n => difference f n x) atTop (𝓝 0) := by
    filter_upwards [lift hm hf false,lift hm hf true] with x hx hy
    simpa only [difference,sub_self,abs_zero,max_self] using!
      ((hx.sub_const (expectation f)).abs.max (hy.sub_const (expectation f)).abs)
  have hu := tendsto_integral_of_dominated_convergence (fun _ => C+|expectation f|)
    (fun n => (measurable_difference hm n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => diff_le hf x n) hd
  simpa using hu

end
end Tidal.Polarity
