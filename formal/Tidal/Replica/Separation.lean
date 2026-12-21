import Tidal.Replica.Diffeomorphism
import Tidal.Panorama.Domain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

def distortion (s : Model) (r : Reference) := 1/exp r.κ+r.first s+r.second s

theorem distort_pos (s : Model) (r : Reference) : 0 < distortion s r :=
  add_pos (add_pos (by positivity) (r.first_pos s)) (r.second_pos s)

variable {p q : Event}

theorem separate (ht : r.o.a ≤ p O) (hu : r.o.a ≤ q O)
    (h : Zoom.Separate ρ (land s r a p) (land s r a q)) :
    Zoom.Separate (ρ/distortion s r) p q := by
  have h₁ := r.first_pos s
  have h₂ := r.second_pos s
  have h₃ : 0 < 1/exp r.κ := by positivity
  refine ⟨r.order.injOn ht hu h.1,?_,?_⟩
  · rcases h.2.1 with he|he
    · left
      have hm : r.label (p B) = r.label (q B) := he
      simpa using congrArg r.angle hm
    right
    rw [div_le_iff₀' (distort_pos ..)]
    change ρ ≤ |r.label (p B)-r.label (q B)| at he
    rw [Reference.label,Reference.label,← sub_div,sub_sub_sub_cancel_right,
      abs_div,abs_of_pos (exp_pos _),div_eq_inv_mul,← one_div] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (by unfold distortion; linarith only [h₁,h₂]) (abs_nonneg _))
  intro he
  have hb := h.2.2 (show r.label (p B) = r.label (q B) by rw [he])
  simp only [land,he,add_sub_add_right_eq_sub,← mul_sub,abs_mul,
    abs_of_pos h₁,abs_of_pos h₂] at hb
  rcases hb with ha|ha
  · exact .inl ⟨mul_left_cancel₀ h₁.ne' (add_right_cancel ha.1),
      mul_left_cancel₀ h₂.ne' (add_right_cancel ha.2)⟩
  right
  rw [div_le_iff₀' (distort_pos ..),mul_add]
  exact ha.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by unfold distortion; linarith only [h₂,h₃]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by unfold distortion; linarith only [h₁,h₃]) (abs_nonneg _)))

def Embedded (s : Model) (r : Reference) (a t x M ρ : ℝ) :=
  ∀ p q : Event, (∀ i, |p i| ≤ M) → (∀ i, |q i| ≤ M) →
    Zoom.Separate ρ (r.position s a t x p) (r.position s a t x q) → p = q

theorem periods (s : Model) (r : Reference) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ a x, Embedded s r a t x M ρ := by
  have hp := Zoom.Chart.periods r.o r.offset hM (div_pos hρ (distort_pos s r))
  filter_upwards [hp,Panorama.available r.o M] with t ht ha a x p q h₁ h₂ he
  have hv := ha r.offset (r.angle x)
  exact ht (r.angle x) p q h₁ h₂ (separate
    ((r.chart t x).active (hv (h₁ O))) ((r.chart t x).active (hv (h₂ O))) he)

end
end Tidal.Replica
