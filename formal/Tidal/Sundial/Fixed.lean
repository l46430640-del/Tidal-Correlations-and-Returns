import Tidal.Sundial.Return
import Tidal.Forecast.Sites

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

def Equal (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (k t : ℝ) :=
  |balance (matrix o γ v t)-1| ≤ exp (-(k*Xi (o.T t)))

def Balanced (o : Orbit) (γ : ℝ → ℝ) (v : ℝ → Velocity) (b : Logbook A C x) (d : ℝ) :=
  ∃ k > 0, (∀ᶠ i in atTop, Equal o γ v k (MotionPeak.peak b.a b.θ i+d) ∧
      Equal o γ v k (b.w.hit i+d) ∧
      ∀ t ∈ arc b.a i, |b.a.o.s t| ≤ log (b.a.T i)^2 → Equal o γ v k (t+d)) ∧
    ∀ᶠ i in atTop, ∀ t ∈ Icc (b.w.hit (b.j i)) (b.w.bit i), Equal o γ v k (t+d)

theorem equal (e : Excerpt o γ v d b) {k : ℝ} (ht : b.a.o.a ≤ t)
    (h : Match b.a b.θ b.v k t) : Equal o γ v k (t+d) := by
  have hs := b.geodesic.zero.ge.trans ht
  have hx : b.a.o.T t = o.T (t+d) := congrFun (e.starts.translate hs) 0
  have hh : matrix b.a.o b.θ b.v t = matrix o γ v (t+d) := e.matrix hs
  rwa [Equal,← hh,← hx]

theorem measured (e : Excerpt o γ v d b)
    (hm : moving b.a.o c (b.θ 0) b.start) : Balanced o γ v b d := by
  have h := Forecast.path b.track b.clear
  obtain ⟨k,hk,hh,hc⟩ := power b.track.toControlled b.geodesic hm
  have hr := hc h
  refine ⟨k,hk,?_,?_⟩
  · filter_upwards [hh,hr,Transits.spans h b.track.toControlled] with i hi hu hs
    have h₁ := hu.2 _ (.inl rfl)
    rw [(b.record.hits _ _ hs.negative).2] at h₁
    exact ⟨equal e (active (MotionPeak.inside ..)) hu.1,
      equal e (active (b.record.hitArc i)) h₁,fun t ht hx => equal e (active ht) (hi t ht hx)⟩
  filter_upwards [Forecast.sites b.track b.chain b.record b.clear,
    b.chain.increasing.tendsto_atTop.eventually hr] with i hi hu t ht
  rw [← hi.1] at ht
  exact equal e (active (Transits.holds ht)) (hu.2 t (.inr ⟨b.chain.right i,ht⟩))

theorem regular (h : Survey o C) (m : Mark) :
    ∀ᵐ p ∂volume,
      let γ := fun s => Particle.path o m p s 0
      let v := velocity o m (Particle.path o m p)
      Liouville.Fast v ∧ ∀ L, ∃ A ≥ L, ∃ d ≥ max L 1, ∃ x, ∃ b : Logbook A C x,
        Excerpt o γ v d b ∧ Timed o γ v b.a d True ∧ Balanced o γ v b d := by
  filter_upwards [h.free_fall m] with p hp
  refine ⟨hp.1,fun L => ?_⟩
  obtain ⟨A,ha,d,hd,x,b,e,c,hm⟩ := hp.2 L
  refine ⟨A,ha,d,hd,x,b,e,?_,measured e hm⟩
  simpa only [hm] using timing e c

end
end Tidal.Sundial
