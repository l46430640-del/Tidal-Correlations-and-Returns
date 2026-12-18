import Tidal.Science.Main

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {A C z : ℝ} {b : Logbook A C z} {g g' : Weaver.Metric}

/-- A local copy transports the entire time series in the same axes, including
the magnitudes of both tides. No invariant or threshold is needed. -/
theorem Actual.matrices (h : Actual g b) (h' : Actual g' b) (f : Axes b) :
    EqOn (f.weyl g) (f.weyl g') b.life := by
  intro t ht
  have hp : 0 ≤ b.parameter t := (b.time ht).1
  unfold Axes.weyl Axes.matrix
  rw [Gauge.rest_change _ _ (f.ortho _ hp) (b.geodesic.unit _ hp),
    Gauge.rest_change g' _ (f.ortho _ hp) (b.geodesic.unit _ hp),h.measurement _ hp,
    h'.measurement _ hp]

/-- A position in a specified arc and a future unit timelike direction. -/
structure Rider (I : Set ℝ) where
  x : ℝ
  v : Particle.Velocity
  inside : x ∈ I
  unit : v.unit

/-- Choose the records separately. A record may depend on its own expansion
and launch, but not on the partner, the perturbation or the orbit shear. -/
structure Assembly (δ d C σ : ℝ) (u : Flux.Base) (S : Set ℝ) where
  west : ∀ l : S, Rider (Data.first d) → Logbook (u 0) C (Selection.record u l)
  east : ∀ m : S, Rider (Data.second d) → Logbook (u 0) C (Selection.record u m)
  changes : S → Set ℝ
  stays : ∀ (l : S) ε, l.val + step (changes l) ε ∈ S
  model : ∀ (c : ℝ) (l : S), Family δ d C σ l c u (changes l)

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  (N : Assembly δ d C σ u S) {w : ℕ → ℕ → ℝ}

def rate (l : S) (ε : ℝ) : S := ⟨_,N.stays l ε⟩

@[simp] theorem rate_zero (l : S) : N.rate l 0 = l := by
  apply Subtype.ext
  simp [rate,step]

theorem rate_mem {l : S} {ε : ℝ} (he : ε ∈ N.changes l) :
    (N.rate l ε).val = l.val + ε := by simp [rate,step,he]

def series (l : S) (y : Rider (Data.second d)) (ε : ℝ) :
    Logbook (u 0) C (phases u l (N.changes l) ε) := N.east (N.rate l ε) y

structure Aligned (w : ℕ → ℕ → ℝ) : Prop where
  full : ∀ l, MeasurableSet (N.changes l) ∧ N.changes l ⊆ Ioi (0:ℝ) ∧ RightFull (N.changes l)
  complete : ∀ c l, (N.model c l).Complete w
  ready : Ready (u 0) C d
  wide : d < π/4
  tests : ∀ n i, w n i ∈ Icc (0:ℝ) 1
  typical : ∀ l, ∀ ε ∈ N.changes l,
    let p := (Selection.record u l,phases u l (N.changes l) ε)
    Protected p ∧ Schedules w p ∧ Schedules w p.swap
  here : ∀ c l x, (N.west l x).a = (N.model c l).f 0 ∧
    (N.west l x).θ 0 = x.x ∧ (N.west l x).start = x.v
  there : ∀ c l ε y, (N.east (N.rate l ε) y).a = (N.model c l).f ε ∧
    (N.east (N.rate l ε) y).θ 0 = y.x ∧ (N.east (N.rate l ε) y).start = y.v

end Assembly

end
end Tidal.Letter
