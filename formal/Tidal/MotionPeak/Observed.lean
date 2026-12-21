import Tidal.MotionPeak.Jacobi
import Tidal.MotionPeak.Tests
import Tidal.MotionPeak.Drift
import Tidal.Chronicles.Enumeration
import Tidal.Rigidity.Patch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Generic Chronicles
variable {x y τ : ℝ} {J : ℕ → ℕ} {b : Bool} {E B : Set ℝ}
  {F : ℝ → ℝ} {R : ℕ → ℝ}

def events (b : Bool) (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) :=
  {t | IsLocalMax (if b then separation o γ u else length o γ) t}

def quotient (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  Passage.quotient (Matrix.trace (Instant.matrix o γ u t ^ 2))

def value (o : Orbit) (γ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  Panorama.parameter (Panorama.fromInvariant (max 0 (quotient o γ u t)))

def dates (a : Train) (d : ℝ) (γ : ℝ → ℝ) := peak a (shift d γ)

theorem incidence (s : Later o a.o d) (g : Geodesic o γ u) (ht : 0 < t) :
    t+d ∈ events b o γ u ↔ IsLocalMax (length a.o (shift d γ)) t := by
  have hh : t+d ∈ events b o γ u ↔ IsLocalMax (length o γ) (t+d) := by
    cases b
    · exact Iff.rfl
    exact maxima g (add_pos_of_pos_of_nonneg ht s.time)
  rw [hh]
  constructor
  · intro h
    have hl : Tendsto (fun y : ℝ => y+d) (𝓝 t) (𝓝 (t+d)) :=
      (continuousAt_id' (y := t)).tendsto.add_const d
    filter_upwards [hl.eventually h,eventually_gt_nhds ht] with y hy hx
    change U a.o y _ ≤ U a.o t _
    rw [Device.height s hx.le,Device.height s ht.le]
    exact hy
  intro h
  have hl : Tendsto (fun y : ℝ => y-d) (𝓝 (t+d)) (𝓝 t) := by
    simpa only [add_sub_cancel_right] using (continuousAt_id' (y := t+d)).tendsto.sub_const d
  filter_upwards [hl.eventually h,hl.eventually (eventually_gt_nhds ht)] with y hy hx
  change U a.o (y-d) (γ (y-d+d)) ≤ U a.o t (γ (t+d)) at hy
  rw [Device.height s hx.le,Device.height s ht.le,sub_add_cancel] at hy
  exact hy

theorem readout (s : Later o a.o d) (g : Geodesic o γ u) (ht : 0 ≤ t) :
    quotient o γ u (t+d) = scalar a.o t (shift d γ t) := by
  have hv := g.unit _ (add_nonneg ht s.time)
  rw [quotient,show Matrix.trace (Instant.matrix o γ u (t+d)^2) =
    Rigidity.scalar o (t+d,γ (t+d)) from Rigidity.observed (o := o) hv (t+d,γ (t+d)),scalar]
  simp only [Rigidity.scalar,s.pose ht,s.lapse ht,Generic.shift]

theorem walks (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ) :
    ∀ᶠ i in atTop, Walk a i C δ 96 (shift d γ) (transverse (shift d u)) := by
  filter_upwards [late e.control 96 p.margin,Transits.tail a (journey e.later p).away]
    with i hi hh using fall hi hh (e.later.geodesic g)

theorem enumerates (e : Origin o C d a x J) (g : Geodesic o γ u) (p : Transits.Path o γ δ)
    (b : Bool) :
    ∀ᶠ i in atTop, dates a d γ i < crest a i ∧
      ∀ t ∈ arc a i, t+d ∈ events b o γ u ↔ t = dates a d γ i := by
  filter_upwards [walks e g p,Transits.tail a (eventually_gt_atTop 0)] with i hi hs
  exact ⟨hi.local_max.1.2,fun t ht =>
    (incidence e.later g (hs _ ht)).trans (hi.single ht)⟩

end
end Tidal.MotionPeak
