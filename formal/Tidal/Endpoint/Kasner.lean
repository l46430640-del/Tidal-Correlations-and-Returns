import Tidal.Endpoint.Frame

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}
open Taub (lo mid hi d value)

def exponents (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![lo q,mid q,hi q]

def diagonal (q : ℝ) : Mat :=
  Matrix.diagonal ![(value (lo q):ℂ),(value (mid q):ℂ),(value (hi q):ℂ)]

theorem clock (q : ℝ) : L (settled (2*q)) = d q := by
  simp [L,tr,frame,Vacuum.full,Vacuum.form,settled,rest,d]
  ring

theorem exponents_eq (q : ℝ) : expansion (settled (2*q)) = exponents q := by
  rw [expansion,clock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [settled,rest,exponents,lo,mid,hi,d] <;>
    ring

theorem diagonal_eq (q : ℝ) : tidal (settled (2*q)) = diagonal q := by
  have hq : (d q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((clock q).symm ▸ (positive _).ne')
  rw [tidal,clock]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,Vacuum.full,Vacuum.form,Vacuum.variation,settled,rest,W,combine,E,M,
      Sym.entry,diagonal,lo,mid,hi,value,Complex.mk_eq_add_mul_I] <;>
    field_simp <;> simp [d] <;> ring

end
end Tidal.Endpoint
