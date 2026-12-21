import Tidal.Periods.Reconstruction
import Tidal.Periods.Criterion
import Tidal.Optical.Terminal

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

/-- Both maps in the geodesic data theorem with precisely the same
optical length hypothesis. The cylinder is for each specified pair of
charges, including the zero pair. -/
theorem geodesic_data (h : Radial s r) (hf : finiteTravel s) :
    let _ : Fact (0 < s.P) := ⟨s.period⟩
    (∃ e : Phase s.P ≃ₜ Phase s.P, (e : Phase s.P → Phase s.P) = fullMap s.P (finish s) ∧
      MeasurePreserving e volume volume ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (flow s T)) e atTop ∧
      TendstoLocallyUniformly (fun T => fullMap s.P (inverse s T)) e.symm atTop) ∧
    ∀ μ, ∃ f : Cylinder s.P ≃ₜ Cylinder s.P,
      (f : Cylinder s.P → Cylinder s.P) = reduced s.P (endPlane s μ) ∧
      MeasurePreserving f volume volume ∧
      TendstoLocallyUniformly (fun T => reduced s.P (evolve s μ T)) f atTop ∧
      TendstoLocallyUniformly (fun T => reduced s.P (slice (inverse s T) μ)) f.symm atTop := by
  let _ : Fact (0 < s.P) := ⟨s.period⟩
  obtain ⟨_,hw⟩ := (finiteTravel_iff h).mp hf
  obtain ⟨⟨e,he,_,hi⟩,hv⟩ := reversible h hw.terminal
  have hh := local_uniform h hw
  refine ⟨⟨e,he,by rw [he]; exact (arrival h hw).2.2.2.1,by rw [he]; exact hh,hi⟩,fun μ => ?_⟩
  obtain ⟨f,hf',_,hg⟩ := hv μ
  refine ⟨f,hf',by rw [hf']; exact (transverse h hw μ).2.2.2.1,?_,hg⟩
  have hl := slice_convergence ((eventually_ge_atTop s.A).mono (fun _ ht => flow_deck ht))
    (h.finish_deck hw) hh μ
  have hq : slice (finish s) μ = endPlane s μ := funext fun q => by
    rw [slice,(h.coordinates hw _).1]
  rw [hq,← hf'] at hl
  exact hl

end
end Tidal.Periods
