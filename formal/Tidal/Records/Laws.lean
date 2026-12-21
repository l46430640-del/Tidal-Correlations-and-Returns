import Tidal.Records.Bands
import Tidal.Records.Position

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

variable {m : Device}

structure Laws (s : Model) (γ : ℝ → ℝ) (m : Device) : Prop where
  area : Chronicles.Rates (events s γ m) (value s γ m) log
  curve : ∃ L H, Dates (events s γ m) L H ∧ Profile s γ (events s γ m) (value s γ m) L H
  blocks : GaussRecord (events s γ m) (value s γ m)

structure Timed (s : Model) (γ : ℝ → ℝ) (m : Device) (Q : ℝ → ℝ) : Prop extends Laws s γ m where
  clock : ∀ τ > 0, Chronicles.Rates (events s γ m) (value s γ m) (proper Q τ)

def Sampling (s : Model) (γ : ℝ → ℝ) :=
  Flexible (samples (passages s γ) (parameter s γ) (Iio 2)) (endings s γ) (parameter s γ)

def Returns (s : Model) (x : ℝ) :=
  (∀ m, Timed s (fun _ => x) m (Replica.left s x)) ∧ Sampling s (fun _ => x)

def Flight (s : Model) (γ Q : ℝ → ℝ) :=
  Timed s γ .curvature Q ∧ Sampling s γ

theorem laws (hs : Survey r.o C) (hp : Transits.Path r.o (r.line γ) δ)
    (hc : Copies s r γ) (h : Reads s r γ m) : Laws s γ m := by
  obtain ⟨L,H,h₁,h₂⟩ := common hs hp h
  exact ⟨rates h (Chronicles.causal hs hp (.of_forall rests) m) (scale r),
    ⟨L,H,h₁,h₂ _ _ hc hp⟩,gauss h (retained hs hp (.of_forall rests) m)⟩

theorem timed (hs : Survey r.o C) (hp : Transits.Path r.o (r.line γ) δ)
    (hc : Copies s r γ) (h : Reads s r γ m) (hq : Scale r Q) : Timed s γ m Q :=
  ⟨laws hs hp hc h,fun τ hτ =>
    rates h (Chronicles.causal hs hp (.of_forall rests) m) (hq τ hτ)⟩

theorem sampling (hs : Survey r.o C) (hp : Transits.Path r.o (r.line γ) δ)
    (hc : Copies s r γ) : Sampling s γ :=
  flexible (hc.pair.sample _) hc.crossings (any_time hs hp (.of_forall rests))

theorem normal (hs : Survey r.o C) (ha : sin (r.angle x) ≠ 0) (h : Normal s r x) :
    Returns s x := by
  have hp : Transits.Path r.o (r.line (fun _ => x)) |sin (r.angle x)| := fixed r.o ha
  exact ⟨fun m => timed hs hp h (normal_pair h m) (normal_scale h hs),sampling hs hp h⟩

theorem flight (hs : Survey r.o C) (hp : Transits.Path r.o (r.line γ) δ)
    (hc : Copies s r γ) (hq : Scale r Q) : Flight s γ Q :=
  ⟨timed hs hp hc (m := .curvature) hc.pair hq,sampling hs hp hc⟩

end
end Tidal.Records
