import Tidal.Intrinsic.Coframe

open Set Filter Topology Real
namespace Tidal.Intrinsic
noncomputable section
open Tidal.Frame Tidal.Data Axis
open scoped Classical ContDiff

/-! Contract the intrinsic Riemann tensor in a moving frame.
The two differentiated coefficients vanish before summation. -/

variable {u : Flux.Base} {c x : ℝ}

def coeff (u : Flux.Base) (c x : ℝ) (i j k : Index) :=
  (bracket u c x i j k - bracket u c x j k i + bracket u c x k i j)/2

theorem koszul (u : Flux.Base) (c x : ℝ) (i j k : Index) :
    coeff u c x i j k = F u x/ell u * ((signs i j k-signs j k i+signs k i j)/2) := by
  simp only [coeff,bracket_eq]
  ring

theorem vanish (u : Flux.Base) (c x : ℝ) (i j : Index) :
    coeff u c x i i j = 0 ∧ coeff u c x i j i = 0 := by
  simp only [koszul]
  fin_cases i <;> fin_cases j <;> simp +decide [signs]

def curvature (u : Flux.Base) (c x : ℝ) (i j k l : Index) :=
  let Γ := coeff u c
  dir u c x i (fun y => Γ y j k l) - dir u c x j (fun y => Γ y i k l) +
    ∑ m, (Γ x j k m*Γ x i m l - Γ x i k m*Γ x j m l - bracket u c x i j m*Γ x m k l)

theorem sectional (u : Flux.Base) (c x : ℝ) (i j : Index) :
    curvature u c x i j j i =
      (F u x/ell u)^2 * (if i = j then 0 else if i = 0 ∨ j = 0 then 1/4 else -3/4) := by
  simp only [curvature,(vanish ..).1,(vanish ..).2,dir,deriv_const',mul_zero,
    sub_zero,zero_add,Fin.sum_univ_three,koszul,bracket_eq]
  fin_cases i <;> fin_cases j <;> simp +decide [signs] <;> ring

def scalar (u : Flux.Base) (c x : ℝ) := ∑ i, ∑ j, curvature u c x i j j i

theorem intrinsic (u : Flux.Base) (c x : ℝ) :
    scalar u c x = -(F u x^2/(2*ell u^2)) := by
  simp +decide [scalar,sectional,Fin.sum_univ_three]
  ring

theorem hamiltonian (u : Flux.Base) (c l r ε x : ℝ) :
    scalar u c x + defect (k u l r ε x) = 0 := by
  rw [intrinsic,Data.scalar,neg_add_cancel]

end
end Tidal.Intrinsic
