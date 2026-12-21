import Tidal.Volterra.Terminal
import Tidal.Scattering.Full

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

/-- Liouville one-form in a lift of the zero-connection launch gauge. -/
def form : Space →L[ℝ] Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => LinearMap.toContinuousLinearMap
        { toFun := fun v => z.1.2 1*v.1.2 0 + z.1.1 0*v.2 0 + z.1.1 1*v.2 1
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }
      map_add' := by intros; apply ContinuousLinearMap.ext; intro v; simp; ring
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro v; simp; ring }

theorem form_apply (z v : Space) :
    form z v = z.1.2 1*v.1.2 0 + z.1.1 0*v.2 0 + z.1.1 1*v.2 1 := rfl

theorem full : Full form := by
  intro w h
  have he (m k q p x y : ℝ) :
      p*w.1.2 0+m*w.2 0+k*w.2 1-(w.1.2 1*q+w.1.1 0*x+w.1.1 1*y) = 0 :=
    h ((![m,k],![q,p]),![x,y])
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext i
    fin_cases i
    · simpa using he 0 0 0 0 1 0
    simpa using he 0 0 0 0 0 1
  · ext i
    fin_cases i
    · simpa using he 0 0 0 1 0 0
    simpa using he 0 0 1 0 0 0
  ext i
  fin_cases i
  · simpa using he 1 0 0 0 0 0
  simpa using he 0 1 0 0 0 0

end
end Tidal.Optical
