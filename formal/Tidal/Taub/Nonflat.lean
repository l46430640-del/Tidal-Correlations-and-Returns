import Tidal.Taub.Electric

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

open Instant Axis

variable {q : ℝ} (hq : 0 < q)

include hq in
theorem source :
    Matrix.trace (tidal q ^ 2) = ((8*Ranks.Kasner q/27:ℝ):ℂ) ∧
    special (tidal q) = (Ranks.Kasner q:ℂ) := by
  obtain ⟨_,_,hi,he⟩ := kasner hq
  simp only [tidal,special,Matrix.diagonal_pow,Matrix.trace_diagonal,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Pi.pow_apply,add_zero,value]
  rw [add_comm _ ((_:ℂ)^2),add_comm _ ((_:ℂ)^3)]
  unfold realIndex at hi
  constructor
  · convert congrArg Complex.ofReal he using 1
    push_cast
    ring
  convert congrArg Complex.ofReal hi using 1
  push_cast
  ring

theorem nonflat (h : 1 ≤ q) (u : ℝ) :
    let m := diagonal hq
    let W := Tides.physical (m.state u) (m.vol u)
    Vacuum (m.state u).jet ∧ Matrix.trace (W^2) ≠ 0 ∧
      special W = (Ranks.Kasner q:ℂ) ∧ Ranks.Kasner q ∈ Ioc (0:ℝ) 1 ∧
      (special W = 1 ↔ q = 1) := by
  obtain ⟨hn,he⟩ := range h
  obtain ⟨ha,hb⟩ := source hq
  have hp : ((left hq u:ℂ)^2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (clock hq u).1.ne'))
  refine ⟨(diagonal hq).ricci u,?_⟩
  rw [physical,Tides.units hp,hb,Complex.ofReal_eq_one,he,smul_pow,Matrix.trace_smul,ha]
  have hh := hn.1
  exact ⟨mul_ne_zero (pow_ne_zero _ hp) (Complex.ofReal_ne_zero.mpr (by positivity)),
    rfl,hn,Iff.rfl⟩

/-- The remaining ordered point has zero Weyl matrix. -/
def flat : Profile := ⟨1,0,-1,0,one_pos,by norm_num,by norm_num⟩

theorem degenerate (u : ℝ) :
    Tides.physical (flat.state u) (flat.vol u) = 0 := by
  rw [Tides.physical,Profile.diagonal]
  have hz : flat.Z u = 0 := by apply Complex.ext <;> simp [Profile.Z,Profile.y,Profile.zeta,flat]
  have hh : flat.roots u = 0 := by
    funext i
    fin_cases i <;> simp [Profile.roots,hz]
  rw [hh,Pi.zero_def,Matrix.diagonal_zero,smul_zero]

end
end Tidal.Taub
