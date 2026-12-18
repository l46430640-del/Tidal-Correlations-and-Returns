import Tidal.Calibration.Cubic

open Set Filter Topology Real
namespace Tidal.Calibration
noncomputable section
open Tidal.Pencil
open scoped Classical

def inferred (E : ℝ) := (1+Ranks.decode E)^2
def locus := {p : ℝ × ℝ | ∃ u ∈ Ioo (1:ℝ) 4, p = (-hit u,era u)}

variable {P E u : ℝ}

theorem recover (he : 1 < E) :
    inferred E ∈ Ioo (1:ℝ) 4 ∧ era (inferred E) = E := by
  obtain ⟨⟨h₁,h₂⟩,h⟩ := Ranks.decoded he
  refine ⟨?_,h⟩
  unfold inferred
  constructor <;> nlinarith

theorem agreement (he : 1 < E) (hu : u ∈ Ioc (1:ℝ) 4) :
    |P-inferred E*E| ≤ |P-(-hit u)| + 8/3 * |E-era u| := by
  obtain ⟨hv,ha⟩ := recover he
  have hh := (stable (Ioo_subset_Ioc_self hv) hu).2
  rw [ha,← neg_sub_neg (hit u) (hit (inferred E)),graph (inferred E),ha] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hh)

/-- A test with no fitted parameter. The residual controls and is
controlled by the distance (in the max norm) to the full Taub curve. -/
theorem distance (hp : 0 ≤ P) (he : 1 < E) :
    3/11 * |residual P E| ≤ Metric.infDist (P,E) locus ∧
    Metric.infDist (P,E) locus ≤ 4 * |residual P E| := by
  obtain ⟨hv,ha⟩ := recover he
  have hh := conditioning hp (one_pos.trans he) (Ioo_subset_Ioc_self hv) ha
  have hm : (-hit (inferred E),era (inferred E)) ∈ locus := ⟨_,hv,rfl⟩
  constructor
  · rw [Metric.le_infDist ⟨_,hm⟩]
    rintro _ ⟨u,hu,rfl⟩
    simp only [Prod.dist_eq,Real.dist_eq]
    have ht := (agreement (P := P) he (Ioo_subset_Ioc_self hu))
    generalize |P- -hit u| = a at *
    generalize |E-era u| = b at *
    linarith only [ht,hh.2,le_max_left a b,le_max_right a b]
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  simp only [Prod.dist_eq,graph,ha,Real.dist_eq,sub_self,abs_zero,max_eq_left (abs_nonneg (_ : ℝ))]
  linarith only [hh.1]

end
end Tidal.Calibration
