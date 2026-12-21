import Tidal.Singular.Data

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}
variable {s : Scale α} {γ : ℝ} {p : EndData α X}

namespace Margins
variable (h : Margins s R p γ)
include h

theorem rho : Fast h.band R (fun z _ => Complex.exp (-(γ:ℂ)*z.2)) := by
  apply Fast.exp (((Regular.real_const γ).neg).mul .time) h.pos
  filter_upwards with z
  simp

theorem prepared [FiniteDimensional ℂ X] (he : e ∈ R) :
    Prepared h.band R (p.free e γ) := by
  have h₂ : Regular h.band R (fun _ _ => 2) := .const (by simp)
  have hT : Regular h.band R (fun z _ => (z.2:ℂ)) := .time
  have hc := (h₂.mul (.real_const γ)).mul hT
  refine ⟨h.lift h.g,h.fLine,h.dLine,h.lift h.l,h.lift h.m,h.sLine he,
    h.lift (h.l.spatial he),h.lift (h.m.spatial he),h.sLineX he,h.lift h.invn,h.rho,
    Fast.exp (hc.sub (h₂.mul hT)) h.pos ?_,
    Fast.exp (hc.sub (h₂.mul (hT.add h.fLine.1))) (mul_pos (by norm_num : (0:ℝ) < 2) h.pos) ?_,
    Fast.exp (hc.add (h₂.mul h.dLine.1)) (mul_pos (by norm_num : (0:ℝ) < 2) h.pos) ?_⟩
  · filter_upwards [h.band.large X 0] with z hz
    simp [EndData.free]
    linarith [mul_le_mul_of_nonneg_right h.small hz]
  · filter_upwards [h.clearance] with z hz
    simp [EndData.free]
    linarith [hz.2.1]
  · filter_upwards [h.clearance] with z hz
    simp [EndData.free]
    linarith [hz.2.2]

theorem diagonal (e : X) (i : Slot) :
    Regular h.band R (fun z x => (p.free e γ z x).diag i) ∧
    ∀ᶠ z in (h.band.space X).l, 0 ≤ ((p.free e γ z.1 z.2).diag i).re := by
  have h₂ : Regular h.band R (fun _ _ => 2) := .const (by simp)
  have hg : Regular h.band R (fun _ _ => (γ:ℂ)) := .real_const _
  cases i with
  | w =>
    refine ⟨h₂.mul hg,.of_forall fun z => ?_⟩
    simp [Free.diag,EndData.free,h.pos.le]
  | p =>
    refine ⟨(h₂.mul ((Regular.const (c := 1) rfl).add (h.lift h.g).1)).sub hg,?_⟩
    filter_upwards [h.clearance] with z hz
    simp [Free.diag,EndData.free]
    linarith [hz.1,h.pos]
  | _ => exact ⟨hg,.of_forall fun _ => h.pos.le⟩

theorem system [FiniteDimensional ℂ X] (he : e ∈ R) :
    System h.band R (Singular.diagonal (p.free e γ)) (source (p.free e γ)) :=
  (h.prepared he).system (fun j => (h.diagonal e j).1) (fun j => (h.diagonal e j).2)

/-- Analytic solution for all seven weighted corrections on the
half-line from the moving terminal slice. -/
theorem solve [FiniteDimensional ℂ X] (he : e ∈ R) (hen : ‖e‖ ≤ 1) :
    ∃ u, Family h.band R e (Singular.diagonal (p.free e γ)) (source (p.free e γ)) u :=
  (h.system he).solve hen he

end Margins

end
end Tidal.Singular
