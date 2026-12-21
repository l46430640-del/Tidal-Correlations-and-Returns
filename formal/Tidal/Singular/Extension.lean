import Tidal.Singular.Central

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip Jets
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {s : Scale α} {R : Submodule ℝ P} {δ : ℝ} {p : EndData α (ℂ × P)}

namespace EndData

def density (p : EndData α (ℂ × P)) (i : α) (x : ℂ × P) :=
  (-(2:ℂ)⁻¹) * (p.g i x * D (axis P) (p.f i) x)

def adjust (p : EndData α (ℂ × P)) : EndData α (ℂ × P) :=
  {p with d := fun i => extend (p.d i) (p.density i)}

omit [FiniteDimensional ℂ P] in
theorem adjust_center (p : EndData α (ℂ × P)) (i : α) (y : P) :
    p.adjust.d i (0,y) = p.d i (0,y) := Jets.center _ _ _

end EndData

namespace Central
variable (h : Central s (plane R) p δ)
include h

theorem density : Datum s (plane R) p.density :=
  (Datum.const (c := -(2:ℂ)⁻¹) (by simp [Complex.inv_im])).mul
    (h.g.mul (h.f.spatial (axis_real R)))

theorem adjust : Central s (plane R) p.adjust δ := by
  refine ⟨h.late,h.size,h.g,h.f,h.d.extend h.density,h.l,h.m,h.invn,h.pos,?_⟩
  filter_upwards [h.gaps] with i hi
  exact ⟨hi.1,hi.2.1,(congrArg Complex.re (EndData.adjust_center p i 0)).le.trans hi.2.2⟩

theorem balanced : Balanced s (axis P) p.adjust := by
  filter_upwards [derivative_extend h.d.tame h.density.tame] with z hz
  change 2 * D (axis P) (extend (p.d z.1) (p.density z.1)) z.2 +
    p.g z.1 z.2 * D (axis P) (p.f z.1) z.2 = 0
  rw [hz,EndData.density]
  ring

end Central

/-- Terminal construction with the central value of d prescribed
independently. Its spatial extension enforces the exact constraint. -/
theorem adjusted_terminal (h : Central s (plane R) p δ) :
    ∃ y Q, Terminal h.adjust.margins (axis P) y Q :=
  terminal h.adjust.margins (axis_real R) (axis_norm P) h.balanced

end
end Tidal.Singular
