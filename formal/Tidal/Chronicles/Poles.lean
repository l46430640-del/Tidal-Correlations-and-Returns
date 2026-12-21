import Tidal.Chronicles.Frequency
import Tidal.Latitude.Clocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

open Latitude
variable {c : Bool} {L : ℝ}

def poleReading (o : Orbit) (θ t : ℝ) := recover (S (pose o t θ)).re

def level (o : Orbit) (θ L : ℝ) := {t | Up o θ t L}

theorem uphill (h : Later o w d) (ht : 0 ≤ t) (hp : Pole c θ) (L : ℝ) :
    Up w θ t L ↔ t+d ∈ level o θ L := by
  have he : w.p t = o.p (t+d) := congrFun (h.translate ht) 2
  rw [level,mem_ofPred_eq,Latitude.Up,Latitude.Up,upward hp (h.start.le.trans ht),
    upward hp (h.zero.le.trans (add_nonneg ht h.time)),Device.height h ht,he]

theorem decoder (h : Later o a.o d) (ht : 0 ≤ t) (θ : ℝ) :
    reading a t θ = poleReading o θ (t+d) := by
  rw [Latitude.reading,Latitude.signal,h.pose ht]; rfl

theorem exchange {A : Set ℝ} (hf : Frequency A D x)
    (hh : ∀ᶠ t in atTop, t ∈ A ↔ t ∈ E) : Frequency E D x := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp hh
  filter_upwards [hf,eventually_ge_atTop u] with s hs hu'
  refine hs.congr fun t => ?_
  rw [show A ∩ Ico s t = E ∩ Ico s t by
    ext z
    exact and_congr_left fun h => hu z (hu'.trans h.1)]

theorem half (h : Survey o C) (hp : Pole c θ) (hL : 0 < L) (hτ : 0 < τ)
    (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    let E := samples (level o θ L) (poleReading o θ) B
    let f := 3*(log v-log u)/π^2
    Frequency E (fun t => log (o.T t)) f ∧
    Frequency E (fun t => log (log (τ/Duration.left o (fun _ => θ) rest t))) f := by
  obtain ⟨d,_,a,x,J,e⟩ := origin h 0
  have hf := at_time e.control hL hp hu hv hl hh
    (Polarity.area e.chain e.control.tail e.typical (localizes a (fun _ => L)))
  have he : ∀ᶠ t in atTop, t ∈ measuredAt a θ L B ↔
      t ∈ since d (samples (level o θ L) (poleReading o θ) B) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact and_congr (uphill e.later ht hp L) (by rw [decoder e.later ht]; rfl)
  have hs := restart (exchange hf he) e.clock
  exact ⟨hs,Summits.transfer hs (flight_time h hτ (Poles.geodesic h.zero hp.1))⟩

end
end Tidal.Chronicles
