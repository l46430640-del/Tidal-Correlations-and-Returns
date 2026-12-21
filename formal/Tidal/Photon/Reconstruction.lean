import Tidal.Photon.Return
import Tidal.Photon.Schedule

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {X Y : Film} {u : unitInterval} (h : Travel o l)
include h

theorem finite_recover (hu : u ≠ 1) (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
    (hz : X u ∈ alive a) (he : X u = Y u) : X = Y := by
  rcases readings h X u with e | ⟨t,ht,hv,_⟩
  · exact (hu e).elim
  rcases ht.eq_or_lt with e|ht
  · subst t
    rw [(dial_clock h).start] at hv
    have hh : u = 0 := Subtype.ext hv.symm
    subst u
    exact unique h hx hy hz he
  obtain ⟨L,hL⟩ := early_segment h c a ht hv
  exact L.recover h hx hy hz (hL _ hz) he

theorem terminal_recover (g : FinalGauge o c)
    (hx : (a,X) ∈ tracks o c l) (hy : (a,Y) ∈ tracks o c l)
    (hz : mechanical g (X 1) ≠ 0) (he : X 1 = Y 1) : X = Y := by
  obtain ⟨L,hL⟩ := full_segment h g a
  exact L.recover h hx hy (live_of_free g hz a)
    (by rw [hL,regular_iff]; exact hz) he

/-- Uniqueness of the complete history from the indicated data. -/
def Simple (o : Orbit) (c l : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :=
  ∀ X Y : Film, (a,X) ∈ tracks o c l → (a,Y) ∈ tracks o c l → X u = z → Y u = z → X = Y

theorem finite_simple (c : ℝ) (hu : u ≠ 1) (hz : z ∈ alive a) :
    Simple o c l u a z :=
  fun _ _ hx hy ex ey => finite_recover h hu hx hy (ex.symm ▸ hz) (ex.trans ey.symm)

theorem regular_simple (g : FinalGauge o c) (hz : mechanical g z ≠ 0) (a : ℝ) :
    Simple o c l 1 a z :=
  fun _ _ hx hy ex ey => terminal_recover h g hx hy (by rwa [ex]) (ex.trans ey.symm)

theorem continuous_history (hs : Simple o c l u a z) :
    ContinuousAt (fun p : Reading => movie h c p.1 p.2.1 p.2.2) (u,a,z) :=
  single h c fun _ hx he => hs _ _ hx (member h _ _ _ _) he (at_epoch h _ _ _ _)

def inverse (h : Travel o l) (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :=
  if z ∈ alive a then movie h c u a z 0 else z

theorem back_live (c : ℝ) (u : unitInterval) (hz : z ∈ alive a) :
    inverse h c u a z ∈ alive a := by
  rw [inverse,if_pos hz]
  exact invariant h (member h c u a z) u 0 (by rwa [at_epoch])

theorem right (c : ℝ) (u : unitInterval) (a : ℝ) (z : Space) :
    evolve h c u a (inverse h c u a z) = z := by
  by_cases hz : z ∈ alive a
  · have hi := back_live h c u hz
    rw [live h c u hi,send]
    rw [inverse,if_pos hz] at hi ⊢
    rw [← determined h c (member h c u a z) hi rfl,at_epoch]
  simp [inverse,evolve,hz]

theorem left (hz : z ∈ alive a) (hs : Simple o c l u a (evolve h c u a z)) :
    inverse h c u a (evolve h c u a z) = z := by
  rw [inverse,if_pos ((live_iff h c u a z).mpr hz),
    hs _ _ (member h _ _ _ _) (propagates h c a z) (at_epoch h _ _ _ _) (live h c u hz).symm,
    initial]

end
end Tidal.Photon
