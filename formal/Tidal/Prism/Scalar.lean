import Tidal.Prism.Window
import Tidal.Passage.Axial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}


/-- Real part of the quadratic Weyl trace in units of the expansion.
This scalar stays regular even at an outgoing flat endpoint. -/
def intensity (o : Orbit) (t θ : ℝ) :=
  (Matrix.trace (observation o t θ ^ 2)).re / (tr (pose o t θ).rates/lapse o t θ)^4

def amplitude (v : State) := (tsq v).re * v 2 ^ 2 / (16 * denom v ^ 4)

theorem read_amplitude (ht : o.a ≤ t) (θ : ℝ) :
    amplitude (point o t θ) = intensity o t θ := by
  have hh := o.hpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  have hl := lapse_pos ht θ
  have hr := rate_pos ht θ
  have hd : denom (point o t θ) = tr (pose o t θ).rates / o.h t := by
    simp [denom,point,tr,Polar.rates,pose]
    field_simp
    ring
  have hk : point o t θ 2 = √(o.e t)/o.h t := rfl
  rw [amplitude,intensity,tsq,read_wave ht,smul_pow,Matrix.trace_smul,smul_eq_mul,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,hk,hd,factor]
  field_simp
  ring

theorem amplitude_smooth (v : State) (hv : ‖v‖ ≤ 1) : ContDiffAt ℝ 1 amplitude v := by
  have h₁ (i : Fin 8) : |v i| ≤ 1 := (norm_le_pi_norm v i).trans hv
  have he : |v 2*v 3*v 6| ≤ 1 := by
    rw [abs_mul,abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (h₁ 2) (abs_nonneg _) (h₁ 3)) (abs_nonneg _) (h₁ 6)
  have hp : 0 < denom v := by unfold denom; linarith only [(abs_le.mp he).2]
  have ht : ContDiff ℝ 1 (fun w => (tsq w).re) := Complex.reCLM.contDiff.comp smooth_sq
  unfold amplitude
  exact (ht.contDiffAt.mul (by fun_prop)).div (by unfold denom; fun_prop) (by positivity)

theorem amplitude_control :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {v w : State}, ‖v‖ ≤ 1 → ‖w-v‖ ≤ ε →
      |amplitude w-amplitude v| ≤ C*‖w-v‖ := by
  obtain ⟨ε,C,hε,hC,h⟩ := transfer (f := amplitude) (isCompact_closedBall (0:State) 1)
    (fun v hv => amplitude_smooth v (mem_closedBall_zero_iff.mp hv))
  exact ⟨ε,C,hε,hC,fun hv => h (mem_closedBall_zero_iff.mpr hv)⟩

end
end Tidal.Prism
