import Tidal.Science.Axes
import Tidal.Sharp.Resolution

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Spectral

variable {A C x t : ℝ} {g : Weaver.Metric} {b : Logbook A C x} {j : ℕ}

def Logbook.scan (b : Logbook A C x) (ht : t ∈ arc b.a j) : Scan C b.d :=
  ⟨b.a,j,b.track.toControlled,t,b.θ t,ht,((b.track.full j).speed _ ht).1⟩

namespace Actual
variable (p : Actual g b)
include p

theorem scan_event (f : Axes b) (ht : t ∈ arc b.a j)
    (he : Outside (f.index g t)) : event (b.scan ht).pose := by
  have h₀ := b.geodesic.zero.ge.trans (active ht)
  unfold Outside at he
  rw [(f.parts g h₀).1,(f.parts g h₀).2.2,p.sample h₀] at he
  exact he.2.imp (And.intro he.1) (And.intro he.1)

theorem precision {d : ℝ} (hd : 1 ≤ d) (hu : d < 2) :
    ∃ L : ℝ, ∀ j, L ≤ b.a.T (j-1) → ∀ t ∈ arc b.a j, ∀ f : Axes b,
      Outside (f.index g t) →
      let ω := ratio (f.matrix g t)
      |ω-(origin b.a j).q|+|ω-Shadow.q b.a.r j|+
        |Sharp.position (origin b.a j) (body b.a b.θ t)|+
        |discrepancy (body b.a b.θ t) (origin b.a j).q| ≤ exp (-(d*b.a.T j)) := by
  obtain ⟨L,hL⟩ := Sharp.accuracy C b.clear hd hu
  refine ⟨L,fun j hj t ht f he => ?_⟩
  have h₀ := b.geodesic.zero.ge.trans (active ht)
  dsimp only
  rw [(p.axes f h₀).2.2.1]
  exact hL (b.scan ht) hj (p.scan_event f ht he) _ (b.geodesic.unit t h₀)

theorem resolution {γ : ℝ} (hg : 0 ≤ γ) (hu : γ < 1) :
    ∃ L : ℝ, ∀ j, L ≤ b.a.T (j-1) → ∀ t ∈ arc b.a j, ∀ f : Axes b,
      Outside (f.index g t) → ∀ m n : ℕ, 0 < m → 0 < n →
      (m:ℝ) ≤ exp (γ*b.a.T j) → (n:ℝ) ≤ exp (γ*b.a.T j) →
      SameSide (ratio (f.matrix g t)) (Shadow.q b.a.r j) (m/n) := by
  obtain ⟨L,hL⟩ := Sharp.resolution C b.clear hg hu
  refine ⟨L,fun j hj t ht f he m n hm hn hm' hn' => ?_⟩
  have h₀ := b.geodesic.zero.ge.trans (active ht)
  rw [(p.axes f h₀).2.2.1]
  exact (hL (b.scan ht) hj (p.scan_event f ht he) _ (b.geodesic.unit t h₀) _ _ hm hn hm' hn').1

end Actual

end
end Tidal.Letter
