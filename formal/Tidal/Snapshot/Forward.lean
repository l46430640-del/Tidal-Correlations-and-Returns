import Tidal.Snapshot.Determinant

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

variable {r : Polar}

structure Exposure (M : Mat) (r : Polar) (k ρ : ℝ) : Prop where
  value : M = (k:ℂ) • Surge.factored r
  scale : 0 < k
  valid : r.valid
  twist : 0 < r.D
  speed : 0 < ρ
  energy : ρ^2 = r.P^2+r.J^2

def input (r : Polar) (k ρ σ : ℝ) : Data :=
  ⟨(σ:ℂ)*Tides.phase r,σ*r.P/ρ,σ*r.J/ρ,k*ρ^2,r.D/ρ,
    (r.H-r.n)/ρ,r.C/ρ,r.n/ρ⟩

namespace Exposure
variable (h : Exposure M r k ρ)
include h

theorem polar :
    choose M ≠ 0 ∧ ∃ σ : ℝ, σ^2 = 1 ∧ phase M = ↑σ*Tides.phase r := by
  have hp : 0 < (k*r.D*r.J)^2+(-(k*r.D*r.P))^2 := by
    rw [neg_sq,mul_pow (k*r.D),mul_pow (k*r.D),← mul_add,add_comm (r.J^2),← h.energy]
    exact mul_pos (sq_pos_of_pos (mul_pos h.scale h.twist)) (sq_pos_of_pos h.speed)
  apply chosen (phase_norm h.valid) hp
  all_goals simp [h.value,Surge.factored,A,data,pencil,Sym.entry]
  all_goals ring

theorem entries (hσ : phase M = ↑σ*Tides.phase r) (i j : Fin 3) :
    turn M i j = (σ:ℂ)*(k*A r i j) := by
  apply unpack (phase_norm h.valid) hσ
  rw [h.value,Surge.factored,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem normalized (hσ : σ^2 = 1) :
    ‖(input r k ρ σ).z‖ = 1 ∧
    (input r k ρ σ).u^2+(input r k ρ σ).j^2 = 1 ∧
    0 < (input r k ρ σ).b ∧ 4*(input r k ρ σ).N*(input r k ρ σ).b =
      1+(input r k ρ σ).d^2 := by
  have hv := h.speed
  have h₁ : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  simp only [input,norm_mul,phase_norm h.valid,Complex.norm_real,Real.norm_eq_abs,h₁,mul_one,
    div_pow,mul_pow,hσ,one_mul,true_and]
  have hb : 0 < r.H-r.n := by
    apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 4) h.valid.1).le
    rw [h.valid.2.1,← h.energy]
    positivity
  refine ⟨?_,div_pos hb hv,?_⟩
  · rw [← add_div,← h.energy,div_self (by positivity)]
  field_simp
  linarith only [h.valid.2.1,h.energy]

end Exposure

end
end Tidal.Snapshot
