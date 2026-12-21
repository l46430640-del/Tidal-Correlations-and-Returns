import Tidal.Transits.Seed
import Tidal.Transits.Sample

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Spectral Sharp
variable {T : ℕ → ℝ} {V : ℝ → Particle.Velocity}

/-- The same precision as on the cuts is available at an arbitrarily
selected instant between them, including the two endpoints. -/
theorem Admissible.precise (hT : Admissible a γ T) (ha : Controlled a C)
    (h : Path a.o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit) :
    Latitude.Precise a (reading a γ V ∘ T) := by
  have hh := hT.ready ha h
  have hw := hh.mono fun _ hi => hi.1
  have ht := Passage.later (j := id) tendsto_id (hw.mono fun _ hi => hi.arc)
  apply Latitude.exponential ha hw
  intro s hu e
  obtain ⟨X,m⟩ := e.base
  obtain ⟨h',z,n,D,p,M⟩ := central_window e m (hw.filter_mono hu) (γ ∘ T)
  have hz := p.from_zone ((hh.filter_mono hu).mono fun _ hi => hi.2.1)
  obtain ⟨l,r,w,g⟩ := approximate e m (hw.filter_mono hu) M hz
  have hs := Letter.Sensor.sorted p hz M ((hh.filter_mono hu).mono fun _ hi => hi.2.2) g
  apply ((Transits.wing e p g).add (reciprocal e m T)).congr
  filter_upwards [hs,(ht.eventually hv).filter_mono hu,p.location] with i hi hv' ha'
  have hr : (body a γ (T i)).valid := pose_valid (active ha') _
  have hl := lapse_pos (active ha') (γ (T i))
  rw [Function.comp_apply,reading,Boost.rest,hi.ratio_eq (factor_ne hr hl) (fun t =>
    (similar (Boost.orthogonal hv') _ t).trans (full hr hl hi.toSplit t))]
  exact sub_add_sub_cancel ..

end
end Tidal.Transits
