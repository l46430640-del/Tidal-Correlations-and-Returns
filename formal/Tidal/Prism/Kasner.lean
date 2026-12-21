import Tidal.Prism.Bounds
import Tidal.Panorama.Accuracy
import Tidal.Ranks.Bands

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

def gap (σ : Side) (x : ℝ) := 1-(σ.sign:ℝ)*(1/x)

theorem gap_pos (hx : 1 < x) (σ : Side) : 0 < gap σ x := by
  have hp := zero_lt_one.trans hx
  cases σ <;> simp only [gap,Side.sign] <;> field_simp <;> linarith

theorem normal_form (hx : 1 < x) :
    1/x = 2*parameter x/(1+parameter x^2) ∧
    radius x = parameter x/(1+parameter x^2) ∧
    major x = parameter x^2/(1+parameter x^2) := by
  have hp := zero_lt_one.trans (shape hx).ordered
  have hh := zero_lt_one.trans hx
  have he := normalized hx
  field_simp at he
  have h : 1/x = 2*parameter x/(1+parameter x^2) := by field_simp; linarith
  rw [radius,major,show 1/(2*x) = (1/x)/2 by ring,
    show parameter x/(2*x) = parameter x*(1/x)/2 by ring,h]
  exact ⟨rfl,by ring,by ring⟩

def powers (σ : Side) (q : ℝ) : Fin 3 → ℝ :=
  let r := σ.sign (K := ℝ)
  (1+q^2-r*q)⁻¹ • ![r*q,q^2-r*q,1-r*q]

theorem limits (hx : 1 < x) (σ : Side) :
    indices (major x) (σ.sign*radius x) = powers σ (parameter x) := by
  obtain ⟨_,hk,hN⟩ := normal_form hx
  rw [hk,hN]
  generalize parameter x = q
  have hn : 1+q^2-σ.sign*q ≠ 0 := by
    rcases σ.cases_sign with h|h <;> rw [h] <;> nlinarith [sq_nonneg (q-1/2),sq_nonneg (q+1/2)]
  have hp : 0 < 1+q^2 := by positivity
  rw [indices,show 1-σ.sign*(q/(1+q^2)) = (1+q^2-σ.sign*q)/(1+q^2) by field_simp]
  funext i
  fin_cases i <;> simp [triple,powers] <;> field_simp
  ring

theorem index_value (hx : 1 < x) (σ : Side) :
    27*(1/x)^2*gap σ x/(2*(1+gap σ x)^3) = Ranks.Kasner (σ.target (parameter x)) := by
  rw [gap,(normal_form hx).1]
  generalize parameter x = q
  have h : 1+q^2 ≠ 0 := by positivity
  have hi : 1+q*(1+q) ≠ 0 := by nlinarith [sq_nonneg (q+1/2)]
  have ho : 1+(q-1)*(1+(q-1)) ≠ 0 := by nlinarith [sq_nonneg (q-1/2)]
  cases σ <;> simp only [Side.sign,Side.target,Ranks.Kasner]
  · rw [show 1+(1- -1*(2*q/(1+q^2))) = 2*(1+q*(1+q))/(1+q^2) by field_simp; ring]
    field_simp
    ring
  rw [show 1+(1-1*(2*q/(1+q^2))) = 2*(1+(q-1)*(1+(q-1)))/(1+q^2) by field_simp; ring]
  field_simp
  ring

end
end Tidal.Prism
