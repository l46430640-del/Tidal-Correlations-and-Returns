import Tidal.Taub.Coframe
import Tidal.Matrix.Invariant
import Tidal.Curvature.Pulse

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Axis Tides

namespace Profile
variable (m : Profile) (u : ℝ)

theorem expansion :
    let r := (m.state u).rates;
    -gamma r X O X = m.y u ∧ -gamma r Y O Y = m.N-m.y u ∧
    -gamma r B O B = 1-m.N-m.y u ∧
    -gamma r X O Y = 0 ∧ -gamma r X O B = 0 ∧ -gamma r Y O B = 0 ∧
    bracket r Y B X = 2*m.zeta u ∧
    (∀ i, bracket r X B i = 0 ∧ bracket r X Y i = 0) := by
  simp [gamma,bracket,tr,state,Polar.rates,y,zeta]
  repeat' apply And.intro
  all_goals try ring1
  intro i
  cases i <;> simp

def roots (u : ℝ) : Fin 3 → ℂ :=
  ![m.Z u*(1-2*m.Z u),m.Z u*(m.Z u-(1-m.N)),m.Z u*(m.Z u-m.N)]

theorem waves :
    W (m.state u).rates (m.state u).jet.b =
      (⟨m.roots u 0,0,0,m.roots u 1,0,m.roots u 2⟩ : Sym ℂ) := by
  apply Frame.Sym.ext
  all_goals apply Complex.ext
  all_goals simp [W,combine,E,M,Polar.jet,Polar.rates,Polar.diff,Polar.turn,
    Polar.bend,state,roots,Z]
  all_goals simp only [y,zeta]
  all_goals first | ring1 |
    (have he := m.radius u; unfold y zeta at he; linarith only [he])

theorem diagonal :
    Matrix.of (Weyl (m.state u).jet) = Matrix.diagonal (m.roots u) := by
  ext i j : 1
  rw [Matrix.of_apply,Polar.tides (m.valid u),m.waves]
  fin_cases i <;> fin_cases j <;> simp [Sym.entry]

theorem tide :
    special (physical (m.state u) (m.vol u)) = Cuts.pulse m.N (1-m.N) (m.Z u) := by
  have hne : (m.vol u:ℂ) ≠ 0 := by exact_mod_cast (m.volpos u).ne'
  rw [physical,m.diagonal,units (by simp [hne]),special,Matrix.diagonal_pow,Matrix.diagonal_pow]
  simp [Matrix.trace,Fin.sum_univ_succ,roots,Cuts.pulse,Cuts.traces]
  ring

theorem index :
    S (m.state u) = Cuts.pulse m.N (1-m.N) (m.Z u) :=
  (physical_index (m.valid u) (m.volpos u)).symm.trans (m.tide u)

end Profile

end
end Tidal.Taub
