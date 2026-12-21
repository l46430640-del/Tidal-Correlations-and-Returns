import Tidal.Photon.Structure
import Tidal.Photon.Reconstruction

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {F : Space → Space}

theorem Shape.reduced (hf : Shape F) (hi : Function.Injective F)
    (he : (F z).1 = (F w).1) : z.1 = w.1 := by
  let y : Space := (w.1,(F z).2-(F (w.1,0)).2)
  have hy : F z = F y := by
    refine Prod.ext (he.trans ((hf w).1.trans (hf y).1.symm)) ?_
    rw [(hf y).2]
    exact (sub_add_cancel ..).symm
  change z.1 = y.1
  exact congrArg Prod.fst (hi hy)

theorem Shape.lift (hf : Shape F) (he : (F z).2 = (F w).2) (hh : z.1 = w.1) : z = w := by
  rw [(hf z).2,(hf w).2,hh] at he
  exact Prod.ext hh (add_right_cancel he)

variable {X Y : Film} {u : unitInterval} (h : Travel o l)

theorem invert (hs : ∀ z ∈ alive a, Simple o c l u a z) :
    Function.LeftInverse (inverse h c u a) (evolve h c u a) := by
  intro z
  by_cases hz : z ∈ alive a
  · exact left h hz (hs _ ((live_iff h c u a z).mpr hz))
  simp [evolve,inverse,hz]

theorem reading_eq (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a) (v : unitInterval) :
    evolve h c v a (X 0) = X v := by
  rw [live h c v hz,send,← determined h c hx hz rfl]

include h in
theorem reduced_recover (hu : u ≠ 1) (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
    (hz : X 0 ∈ alive a) (hw : Y 0 ∈ alive a)
    (he : (X u).1 = (Y u).1) (hf : (X 1).2 = (Y 1).2) : X = Y := by
  rw [← reading_eq h hx hz u,← reading_eq h hy hw u] at he
  rw [← reading_eq h hx hz 1,← reading_eq h hy hw 1] at hf
  have hj := (invert h (a := a) (fun _ hv => finite_simple h c hu hv)).injective
  exact unique h hx hy hz ((triangular h c 1 a).lift hf ((triangular h c u a).reduced hj he))

end
end Tidal.Photon
