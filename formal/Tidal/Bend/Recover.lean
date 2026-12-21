import Tidal.Bend.Rigidity
import Tidal.Photon.Recover

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

theorem reduced (g : FinalGauge o c) (he : w.1.1 = z.1.1)
    (hx : z.1.2 0 = w.1.2 0) (hr : mechanical g z = mechanical g w) : z.1 = w.1 := by
  rw [mechanical,mechanical,he,hx] at hr
  refine Prod.ext he.symm ?_
  ext i
  fin_cases i
  · exact hx
  change z.1.2 1 = w.1.2 1
  linarith only [hr]

theorem recover (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
    (he : X 1 = Y 1) (hμ : (X 1).1.1 ≠ 0) (hr : mechanical g (X 1) = 0) : X = Y := by
  obtain ⟨t,ht,hθ,hρ⟩ := ((eventually_ge_atTop 0).and (rigidity h hx hy he hμ hr)).exists
  have hz : X 1 ∈ alive a := .inr (.inl hμ)
  have hu := (dial_clock h).range ht
  let u : unitInterval := ⟨dial o l t,hu.1,hu.2.le⟩
  have hv : u ≠ 1 := fun h' => hu.2.ne (congrArg Subtype.val h')
  have hi := reduced g (same_charge h hx hy he t) hθ hρ
  change (Volterra.extend X u).1 = (Volterra.extend Y u).1 at hi
  rw [Volterra.extend_eq,Volterra.extend_eq] at hi
  exact reduced_recover h hv hx hy (invariant h hx 1 0 hz)
    (invariant h hy 1 0 (he ▸ hz)) hi (congrArg Prod.snd he)

end
end Tidal.Bend
