import Tidal.Tetrad.Arrivals

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

/-- Uniformity in the whole velocity hyperboloid: after fixing a late
launch slice, use the very same sweeps for every geodesic. -/
theorem fall (h : Radial s r) (hs : Survey r.o C) (hd : 0 < δ) :
    ∀ᶠ T in atTop, (∀ x v, Particle.Velocity.unit v →
      ∃ γ w, Falling s T γ w ∧ γ T = x ∧ w T = v) ∧
    (∀ γ w, Falling s T γ w → 3*δ ≤ |sin (r.angle (γ T))| →
      Tendsto γ atTop (𝓝 (destination γ)) ∧ 2*δ ≤ |sin (r.angle (destination γ))| ∧
      FreeFall.Complete s T γ w) ∧
    ∃ d, ∃ a : Train, T ≤ r.clock d ∧ Later r.o a.o d ∧ Controlled a C ∧
      ∀ β < 1, ∀ᶠ i in atTop, ∀ γ w, Falling s T γ w → 3*δ ≤ |sin (r.angle (γ T))| →
      ∃ p n u, Peaks s r a i d γ (destination γ) β p n u := by
  filter_upwards [arrivals h hs hd,eventually_ge_atTop s.A] with T hh hT
  obtain ⟨d,_,_,_,a,hd',_,g⟩ := checkpoint hs.returns hd (r.time T)
  have f := g.later hs.zero rfl
  have ht := (h.earlier hT).ge.trans (r.order.monotoneOn (r.time_mem T)
    (h.zero.le.trans f.time) hd')
  refine ⟨?_,hh,d,a,ht,f,g.control,fun β hb => ?_⟩
  · intro x v hv
    obtain ⟨μ,q,hx,hv⟩ := slice h hT x hv
    exact ⟨_,_,fun _ hu => FreeFall.free s μ q _ (hT.trans hu),hx,hv⟩
  filter_upwards [peaks h f g.control hd hb] with i hi γ w hg hx
  obtain ⟨he,hb',_⟩ := hh γ w hg hx
  exact ⟨_,_,_,hi _ _ (start h f ht hg) _ hb'
    ((r.continuous.tendsto _).comp (he.comp (r.late.comp
      (tendsto_atTop_add_const_right atTop d tendsto_id))))⟩

end
end Tidal.Tetrad
