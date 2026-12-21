import Tidal.Periods.Basic
import Tidal.Periods.Measure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l : ℝ} {μ : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

abbrev Cylinder (P : ℝ) := AddCircle P × ℝ
abbrev Fiber := AddCircle (1:ℝ) × AddCircle (1:ℝ)
abbrev Phase (P : ℝ) := (Plane × Cylinder P) × Fiber

def plane (P : ℝ) (p : Plane) : Cylinder P := (p 0,p 1)
def orbit (ξ : Plane) : Fiber := (ξ 0,ξ 1)
def mark (P : ℝ) (z : Space) : Phase P := ((z.1.1,plane P z.1.2),orbit z.2)

def base (P : ℝ) := pair ⁻¹' (Ioc 0 P ×ˢ univ)
def sectionSet (P : ℝ) := ((univ : Set Plane) ×ˢ base P) ×ˢ (pair ⁻¹' (Ioc 0 1 ×ˢ Ioc 0 1))
def step (P : ℝ) (i : ℤ × Fin 1) := jump P i.1
def turns (i : ℤ × ℤ) := pair.symm (i.1 • (1:ℝ),i.2 • (1:ℝ))

abbrev Lattice := (Fin 1 × ℤ × Fin 1) × ℤ × ℤ
def lattice (P : ℝ) (i : Lattice) : Space := ((0,step P i.1.2),turns i.2)

theorem cylinder (P : ℝ) [Fact (0 < P)] : Cell (plane P) (base P) (step P) :=
  ((circle P).prod (plain ℝ)).pairing

theorem cyclic : Cell orbit (pair ⁻¹' (Ioc 0 1 ×ˢ Ioc 0 1)) turns :=
  ((circle 1).prod (circle 1)).pairing

theorem full (P : ℝ) [Fact (0 < P)] : Cell (mark P) (sectionSet P) (lattice P) :=
  ((plain Plane).prod (cylinder P)).prod cyclic

theorem respects {M : Space → Space} (h : DeckMap P M) : Respects (lattice P) M := by
  have he (z : Space) (i : Lattice) :
      z+lattice P i = translate P i.1.2.1 (turns i.2) z := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact add_zero _
  intro z i
  rw [he,he,h]

theorem on_plane {f : Plane → Plane} (h : Deck P f) : Respects (step P) f :=
  fun q i => h q i.1

end
end Tidal.Periods
