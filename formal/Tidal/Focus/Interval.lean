import Tidal.Focus.Focusing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {B : ℝ} {x r w τ : ℝ → ℝ} {v : ℝ → Frame.Vector}

def read (A B t : ℝ) := A+(B-A)*t

theorem between (h : A ≤ B) (i : I) : read A B i ∈ Icc A B := by
  unfold read
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) i.2.1),by
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h) i.2.2]⟩

def pull (h : A ≤ B) (hx : ContinuousOn x (Icc A B)) : V :=
  ⟨fun i => x (read A B i),hx.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtype_val)) (between h)⟩

theorem travel_rate (h : A < B) (hx : ContinuousOn x (Icc A B))
    (hr : ContinuousOn r (Icc A B)) (he : ∀ t ∈ Ioo A B, HasDerivAt x (r t) t) :
    Rate (pull h.le hx) (fixed (B-A) * pull h.le hr) := by
  apply rate
  intro i hi
  have hd := sub_pos.mpr h
  have ht : read A B i ∈ Ioo A B := by
    unfold read
    exact ⟨lt_add_of_pos_right _ (mul_pos hd hi.1),by
      linarith only [mul_lt_of_lt_one_right hd hi.2]⟩
  have hv : HasDerivAt (read A B) (B-A) i :=
    (((hasDerivAt_id' (i:ℝ)).const_mul (B-A)).const_add A).congr_deriv (mul_one _)
  have hu := (he _ ht).comp (i:ℝ) hv
  apply (hu.congr_deriv (mul_comm ..)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t hh
  exact extend_eq _ ⟨t,Ioo_subset_Icc_self hh⟩

theorem travel_length (h : A < B) (hx : ContinuousOn τ (Icc A B))
    (hr : ContinuousOn w (Icc A B)) (he : ∀ t ∈ Ioo A B, HasDerivAt τ (w t) t) :
    total (fixed (B-A) * pull h.le hr) = τ B - τ A := by
  rw [(travel_rate h hx hr he).charge]
  change τ (read A B 1) - τ (read A B 0) = _
  simp [read]

end
end Tidal.Focus
