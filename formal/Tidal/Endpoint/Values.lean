import Tidal.Endpoint.Kasner

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Endpoint
noncomputable section
open scoped NNReal

open Tidal.Frame LocalWave Strip Tides
open scoped Matrix
variable {q g n b x : ℝ} {w : Wave}

open Taub (lo mid hi d value)

theorem shape (hq : 1 < q) : Ranks.Kasner q ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := Taub.range hq.le
  exact ⟨ha.1,lt_of_le_of_ne ha.2 (mt hb.mp hq.ne')⟩

theorem traces (hq : 0 < q) :
    Matrix.trace (diagonal q ^ 2) = ((8*Ranks.Kasner q/27:ℝ):ℂ) ∧
    special (diagonal q) = (Ranks.Kasner q:ℂ) := by
  have he (k : ℕ) : Matrix.trace (diagonal q ^ k) = Matrix.trace (Taub.tidal q ^ k) := by
    simp [diagonal,Taub.tidal,Matrix.diagonal_pow,Fin.sum_univ_succ,add_comm]
  rw [he 2,special,he 3,he 2]
  exact Taub.source hq

theorem electric_eq (hq : 0 < q) :
    electric (settled (2*q)) = Real.sqrt (8*Ranks.Kasner q/27) := by
  unfold electric strength
  rw [diagonal_eq,← (Taub.kasner hq).2.2.2]
  simp [diagonal,Fin.sum_univ_succ,value]
  ring_nf

theorem magnetic_eq (q : ℝ) : magnetic (settled (2*q)) = 0 := by
  unfold magnetic strength
  rw [diagonal_eq]
  simp [diagonal,Fin.sum_univ_succ]

theorem index_eq (hq : 0 < q) : index (settled (2*q)) = (Ranks.Kasner q:ℂ) := by
  rw [index,diagonal_eq,(traces hq).2]

theorem nonzero (hq : 1 < q) : Matrix.trace (tidal (settled (2*q)) ^ 2) ≠ 0 := by
  have hh := (shape hq).1
  rw [diagonal_eq,(traces (one_pos.trans hq)).1]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

end
end Tidal.Endpoint
