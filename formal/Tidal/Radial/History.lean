import Tidal.Radial.Parameters
import Tidal.Snapshot.Smooth
import Tidal.Transport.Radial
import Tidal.SliceRank.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Radial
noncomputable section
open scoped NNReal

open Real Turn Geometry Quadrature
variable {R ω c θ K A T x C : ℝ} {v : Flux.Screen}
  {b : Marked.Base} {s f : Model} {o : Orbit}

/-- A single radial motion for the normal and geodesic records.
Its origin is the physical launch slice. -/
structure History (s : Model) (o : Orbit) (c θ ω : ℝ) : Prop where
  initial : Returns.Initial s o (log ω) c θ
  radial : Transport.Radial s (Returns.base o (log ω) c θ)
  evolution : Returns.Evolves (Returns.state s (log ω) θ)
  geometry : Returns.Behavior s (Returns.base o (log ω) c θ)
  rank : ∀ T : ℝ, ∃ D : Finset (AddCircle s.P), D.card ≤ 6 ∧
    ∀ x : ℝ, (x : AddCircle s.P) ∉ D →
      LinearIndependent ℝ ![fderiv ℝ (fun q => (s.scalar q).re) (T,x),
        fderiv ℝ (fun q => (s.scalar q).im) (T,x)]
  reconstruction : ∀ T x,
    let a := Snapshot.decode (s.physical (T,x))
    a.area s.K = exp (-T) ∧ a.record s.K (log ω) x c = s.g.record T
  coordinates : ∀ T U x y : ℝ,
    let a := Snapshot.decode (s.physical (T,x))
    let d := Snapshot.decode (s.physical (U,y))
    (a.clock = d.clock ∧ a.bearing = d.bearing) ↔ T = U ∧ (x : AddCircle s.P) = (y : AddCircle s.P)
  range : ∀ t > 0, ∀ z : ℂ, ‖z‖ = 1 → ∃ T x : ℝ,
    (Snapshot.decode (s.physical (T,x))).clock = t ∧ (Snapshot.decode (s.physical (T,x))).bearing = z

theorem history (h : Returns.Initial s o (log ω) c θ) (h₀ : o.a = 0) : History s o c θ ω := by
  have ht := h.time
  rw [h₀] at ht
  exact ⟨h,⟨h₀,ht,h.period,rfl,Returns.represents h.radial⟩,h.deriv,h.behavior,
    SliceRank.physical h,
    fun T x => (Snapshot.reconstruct h T x).2,fun _ _ _ _ => Snapshot.event h,
    fun _ ht _ hz => Snapshot.onto h ht hz⟩

theorem Realizes.history (h : Realizes R ω v c θ K b s) (hR : 0 < R) (hω : 0 < ω)
    (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    ∃ o : Orbit, o.a = 0 ∧ State.chart o 0 = chart R ω v ∧ History s o c θ ω := by
  obtain ⟨o,h₀,he⟩ := Flux.exists_orbit ((active R ω v).2 ha)
  have hs := (realizes_iff hR hω hn).mp h
  exact ⟨o,h₀,he,Radial.history (hs.initial ((congrArg (State.chart o) h₀).trans he)) h₀⟩

/-- The two measurements need not use the same origin of phase or
the same radial parameters. The area of each event may be unknown. -/
theorem one_reading {w : Flux.Screen} {d U : ℝ}
    (hs : Realizes R ω v c θ K b s) (hf : Realizes R ω w c d K b f)
    (hR : 0 < R) (hω : 0 < ω)
    (hn : 0 < v 2) (hm : 0 < w 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0) (hb : w 0 ≠ 0 ∨ w 1 ≠ 0)
    (he : s.physical (T,x) = f.physical (U,x)) : T = U ∧ s = f := by
  obtain ⟨_,_,_,hi⟩ := hs.history hR hω hn ha
  obtain ⟨_,_,_,hj⟩ := hf.history hR hω hm hb
  have ht : s.A = f.A := neg_inj.mp (exp_injective (hs.area.trans hf.area.symm))
  exact Snapshot.unique hi.initial hj.initial (hs.twist.trans hf.twist.symm) ht
    (hs.connection.trans hf.connection.symm) he

end
end Tidal.Radial
