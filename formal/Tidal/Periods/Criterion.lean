import Tidal.Periods.Winding
import Tidal.Tetrad.Shooting
import Tidal.Transport.Distance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l t : ℝ} {μ q : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

open Weaver
open FreeFall (track)

def finiteTravel (s : Geometry.Model) :=
  ∃ l, Tendsto (fun T => ∫ u in s.A..T, Reduced.rays s.g u) atTop (𝓝 l)

variable (h : Radial s r)
include h

theorem finiteTravel_iff : finiteTravel s ↔ ∃ l, Optical.Travel r.o l := by
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨_,h.travel_iff.mpr hl⟩
  rintro ⟨l,hl⟩
  refine ⟨l/Real.exp r.κ,h.travel_iff.mp ⟨h.zero,?_⟩⟩
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  exact hl.limit

/-- Necessity can be tested at one prescribed position on one slice,
with the two orbit momenta fixed arbitrarily. -/
theorem meridian_criterion (hT : s.A ≤ T) (μ : Plane) (x : ℝ) :
    finiteTravel s ↔ ∀ q, track s μ q T = x →
      ∃ y : AddCircle s.P, Tendsto (fun t => (track s μ q t : AddCircle s.P)) atTop (𝓝 y) := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  rw [finiteTravel_iff h]
  constructor
  · rintro ⟨_,hw⟩ q _
    exact ⟨_,((circle s.P).continuous.tendsto _).comp (tendsto_pi_nhds.mp (h.plane hw μ q) 0)⟩
  intro hf
  obtain ⟨q,hq,he⟩ := Tetrad.shoot h hT μ x 1
  exact (position_iff h (μ := μ) (q := q) (by rw [he]; exact one_ne_zero)).mp (hf q hq)

end
end Tidal.Periods
