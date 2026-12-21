import Tidal.Surge.Excess
import Tidal.Gauge.Power
import Tidal.Taub.Label

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Tidal.Frame
variable {θ : ℝ}
open Rigidity Tides
open scoped Matrix
variable {r : Polar} {ℓ : ℝ}

def axis (r : Polar) : Fin 3 → ℝ := ![r.P,r.J,0]
def B (r : Polar) := pencil (⟨r.n,r.H,r.D,r.P,r.J,r.C,0⟩ : Input ℝ)
def factored (r : Polar) := Tides.phase r • A r

theorem factored_eq (hr : r.valid) (hℓ : 0 < ℓ) :
    factored r = ((↑(4*ℓ^2:ℝ):ℂ) • physical r ℓ) := by
  rw [physical_eq hr,smul_smul,factored]
  have hh : (ℓ:ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  push_cast
  congr 1
  field_simp

theorem tensors (hr : r.valid) (hh : r.h = 0) (i j : Fin 3) :
    (factored r i j).re = 3*axis r i*axis r j-(r.P^2+r.J^2)*(1 : Matrix (Fin 3) (Fin 3) ℝ) i j ∧
    (factored r i j).im = r.ζ*(B r).entry i j := by
  have hz : r.ζ^2 = 1 := by simpa [hh] using hr.2.2
  have he : r.ζ = 1 ∨ r.ζ = -1 := sq_eq_one_iff.mp hz
  rcases he with he|he <;> fin_cases i <;> fin_cases j <;>
    simp [factored,axis,B,Tides.phase,A,data,pencil,Sym.entry,hh,he,sq] <;> ring

theorem strength (hr : r.valid) (hh : r.h = 0) :
    Optics.electric (factored r) = 6*(r.P^2+r.J^2)^2 := by
  simp [Optics.electric,Fin.sum_univ_succ,fun i j => (tensors hr hh i j).1,axis,Matrix.one_apply]
  ring

theorem symmetric (hr : r.valid) (ℓ : ℝ) : (physical r ℓ)ᵀ = physical r ℓ := by
  ext i j : 1
  rw [Matrix.transpose_apply,physical_eq hr]
  fin_cases i <;> fin_cases j <;> rfl

theorem at_peak (ha : sin θ ≠ 0) (hx : Taub.ξ (o.s t) θ = 0) :
    tilt (o.s t) θ = 0 ∧ |spin (o.s t) θ| = 1 := by
  obtain ⟨_,hh,hz⟩ := Taub.shifted ha (o.s t)
  rw [hx,tanh_zero] at hh
  rw [hx,cosh_zero,div_one] at hz
  exact ⟨hh,hz⟩

end
end Tidal.Surge
