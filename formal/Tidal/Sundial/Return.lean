import Tidal.Sundial.Sweep
import Tidal.Sundial.Both
import Tidal.Forecast.Decision
import Tidal.Generic.Survey

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

open Generic Letter Optics
variable {A d : ℝ} {b : Logbook A C x} {fast : Prop}

def Reading (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (s : ℝ) :=
  Generic.lower (Generic.index o γ v s) ∨ Generic.upper (Generic.index o γ v s)

def Timed (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity)
    (a : Train) (d : ℝ) (fast : Prop) :=
  ∃ c > 0, ∀ L > 1, ∀ᶠ i in atTop, ∀ t ∈ arc a i, Reading o γ v (t+d) →
    ∀ u ≥ crest a i + d, Result o γ v fast L c (t+d) u

variable (e : Excerpt o γ v d b)
include e

theorem transfer (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Result b.a.o b.θ b.v fast L c t u) :
    Result o γ v fast L c (t+d) (u+d) := by
  have hx : b.a.o.T t = o.T (t+d) := congrFun (e.starts.translate ht) 0
  have hy : proper b.a.o b.θ b.v u-proper b.a.o b.θ b.v t =
      proper o γ v (u+d)-proper o γ v (t+d) := by
    rw [e.angle,e.velocity,e.starts.elapsed e.geodesic ht,e.starts.elapsed e.geodesic hu,
      add_sub_add_right_eq_sub]
  have hh : matrix b.a.o b.θ b.v t = matrix o γ v (t+d) := e.matrix ht
  unfold Result at h
  rw [hh,hx,e.left ht,e.left hu,hy] at h
  exact h

theorem timing (c : ℝ) : Timed o γ v b.a d (moving b.a.o c (b.θ 0) b.start) := by
  obtain ⟨k,hk,h⟩ := geodesic b.track.toControlled b.clear b.geodesic c
  refine ⟨k,hk,fun L hL => ?_⟩
  filter_upwards [h L hL] with i hi t ht he u hu
  have ht' := b.geodesic.zero.ge.trans (active ht)
  have hv := le_sub_iff_add_le.mpr hu
  rw [Reading,e.sample ht'] at he
  obtain ⟨hh,_⟩ := (b.track.full _).speed t ht
  have hf := transfer e ht' (ht'.trans (ht.2.trans hv)) (hi t ⟨ht,hh,he⟩ _ hv)
  rwa [sub_add_cancel] at hf

end
end Tidal.Sundial
