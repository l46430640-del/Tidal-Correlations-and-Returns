import Tidal.Circuit.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Circuit
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Tides Rigidity
variable {o : Orbit} {t θ x y c d b : ℝ} {z : ℂ}

def wave (o : Orbit) (t θ : ℝ) := Tides.phase (pose o t θ)
def turn (θ : ℝ) := Complex.exp (θ*Complex.I)
def offset (o : Orbit) (t θ : ℝ) := -wave o t θ*turn θ

theorem parts (θ : ℝ) : turn θ = ⟨cos θ,sin θ⟩ := by
  apply Complex.ext <;> simp [turn,Complex.exp_re,Complex.exp_im]

theorem continuous_wave (o : Orbit) (t : ℝ) : Continuous (wave o t) := by
  have he : wave o t = fun θ => ((tilt (o.s t) θ:ℂ)+spin (o.s t) θ*Complex.I) := by
    funext θ
    apply Complex.ext <;> simp [wave,Tides.phase,pose]
  rw [he]
  have hc : Continuous (cone (o.s t)) := by unfold cone; fun_prop
  have ht : Continuous (tilt (o.s t)) :=
    (show Continuous (fun θ => sinh (o.s t)-cos θ*cosh (o.s t)) by fun_prop).div hc
      fun _ => (cone_pos ..).ne'
  have hs : Continuous (spin (o.s t)) := continuous_sin.div hc fun _ => (cone_pos ..).ne'
  fun_prop

theorem period_wave (o : Orbit) (t θ : ℝ) : wave o t (θ+2*π) = wave o t θ := by
  simp [wave,pose,Tides.phase,tilt,spin,cone]

theorem offset_slit (o : Orbit) (t θ : ℝ) : offset o t θ ∈ Complex.slitPlane := by
  by_cases h : (offset o t θ).im = 0
  · left
    have hc := cone_pos (o.s t) θ
    simp only [offset,parts,wave,Tides.phase,pose,Complex.mul_re,Complex.mul_im,Complex.neg_re,
      Complex.neg_im,tilt,spin] at h ⊢
    by_cases hs : sin θ = 0
    · have hh : cos θ^2 = 1 := by simpa [hs] using sin_sq_add_cos_sq θ
      have he : -((sinh (o.s t)-cos θ*cosh (o.s t))/cone (o.s t) θ)*cos θ = 1 := by
        field_simp
        unfold cone
        linear_combination cosh (o.s t)*hh
      simp [hs,he]
    apply lt_of_mul_lt_mul_right _ hc.le
    rw [zero_mul]
    convert! one_pos (α := ℝ) using 1
    field_simp at h ⊢
    apply mul_right_cancel₀ hs
    linear_combination cos θ*h+sin θ*(sin_sq_add_cos_sq θ)
  exact .inr h

theorem norm_offset (ht : o.a ≤ t) (θ : ℝ) : ‖offset o t θ‖ = 1 := by
  rw [offset,norm_mul,norm_neg,wave,phase_norm (pose_valid ht θ),turn]
  simp

end
end Tidal.Circuit
