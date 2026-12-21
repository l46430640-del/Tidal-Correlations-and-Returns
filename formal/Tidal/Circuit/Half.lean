import Tidal.Circuit.Cycle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

theorem pole (ht : o.a ≤ t) (hθ : sin θ = 0) :
    angle o t θ = -2*θ := by
  have hr : (offset o t θ).im = 0 := by
    simp [offset,parts,wave,Tides.phase,pose,spin,hθ]
  have hu := (offset_slit o t θ).resolve_right (not_not.mpr hr)
  have he : (test o t (wave o t θ)).im = 0 := by
    simp [test,wave,Tides.phase,pose,spin,hθ,sq]
  have hv := (slit ht (z := wave o t θ) (phase_norm (pose_valid ht θ)).le).resolve_right
    (not_not.mpr he)
  rw [angle,Complex.arg_eq_zero_iff.mpr ⟨hu.le,hr⟩,Complex.arg_eq_zero_iff.mpr ⟨hv.le,he⟩]
  ring

theorem half (ht : o.a ≤ t) (hx : sin x = 0) {a : ℝ} (h : a ∈ Ioo (0:ℝ) (2*π)) :
    ∃ θ ∈ Ioo x (x+π), angle o t θ = -2*x-a := by
  have hh := pole ht hx
  have he := pole (o := o) (t := t) (θ := x+π) ht (by simp [sin_add,hx])
  have hl : angle o t (x+π) < -2*x-a := by linarith only [h.2,he]
  have hr : -2*x-a < angle o t x := by linarith only [h.1,hh]
  obtain ⟨θ,hθ,ha⟩ := intermediate_value_Icc' (le_add_of_nonneg_right pi_pos.le)
    (continuous_angle ht).continuousOn ⟨hl.le,hr.le⟩
  refine ⟨θ,⟨hθ.1.lt_of_ne ?_,hθ.2.lt_of_ne ?_⟩,ha⟩
  · rintro rfl; exact hr.ne ha.symm
  rintro rfl
  exact hl.ne ha

theorem twice (hx : sin x = 0) : turn (-2*x) = 1 := by
    have hc : cos x^2 = 1 := by simpa [hx] using sin_sq_add_cos_sq x
    rw [neg_mul,parts,cos_neg,sin_neg,cos_two_mul,sin_two_mul,hx,hc]
    apply Complex.ext <;> norm_num

theorem ray (ht : o.a ≤ t) (hx : sin x = 0) {a : ℝ} (h : a ∈ Ioo (0:ℝ) (2*π)) :
    ∃ θ ∈ Ioo x (x+π), ∃ b : ℝ, 0 < b ∧ scalar o (t,θ) = (b:ℂ)*turn (-a) := by
  obtain ⟨θ,hθ,he⟩ := half ht hx h
  obtain ⟨b,hb,hv⟩ := (radial ht).value θ
  have hh := twice hx
  rw [he,sub_eq_add_neg,multiply,hh,one_mul] at hv
  exact ⟨θ,hθ,b,hb,hv⟩

end
end Tidal.Circuit
