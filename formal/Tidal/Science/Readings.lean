import Tidal.Dial.Photo
import Tidal.Window.Frequency

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Particle Tides Instant

variable {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

/-- All tests use one and the same complex matrix in the chosen triad.
The switch between the two clocks is itself a measured quantity. -/
structure Readings (g : Weaver.Metric) (f : Axes b) : Prop where
  crossings : ∀ t ∈ b.life,
    (((f.signal g t).im = 0 ∧ 1 < (f.signal g t).re) ↔ ∃ k, t = b.beat k) ∧
    (((f.signal g t).im = 0 ∧ (f.signal g t).re < 0) ↔
      ∃ j, b.w.initial ≤ j ∧ t = b.pulse j)
  transverse : ∀ t ∈ b.life, Spectral.Outside (f.signal g t) →
    ∃ d ≠ 0, HasDerivWithinAt (fun u => (f.signal g u).im) d b.life t
  read : ∀ k, (b.word k = true ↔ 27/2 < (f.signal g (b.beat k)).re) ∧
    b.rank k = U (f.weyl g (b.beat k)) ∧ b.length k = (f.era g k).ncard ∧
    (b.picked k ↔ ∃ u ∈ f.era g k, Spectral.recover (f.signal g u) ∈ Ioo (5/2:ℝ) 3)
  negative : ∀ i, b.w.initial ≤ i →
    let s := f.upcoming g (b.pulse i) (b.pulse (i+1))
    let a := (f.signal g (b.pulse i)).re
    (a < -4 ↔ s.Nonempty) ∧ s.Subsingleton ∧
      ∀ t ∈ s, (a < -27 ↔ 27/2 < (f.signal g t).re)
  clocks : ∀ c, let fast := moving b.a.o c (b.θ 0) b.start
    ClockAt b b.w.bit (f.weyl g) fast ∧ ClockAt b b.w.hit (f.weyl g) fast
  area : ∀ c, moving b.a.o c (b.θ 0) b.start →
    Cost.Reads atTop b.a.o b.w.bit (fun i => f.weyl g (b.beat i)) ∧
    Cost.Reads atTop b.a.o b.w.hit (fun i => f.weyl g (b.pulse i))
  power : ∀ c, moving b.a.o c (b.θ 0) b.start → Prediction g f
  cutoff : ∀ τ > 0, ∀ L > 0,
    IsLeast (f.region g τ L) (f.stop g τ L .curvature) ∧
    (∀ i : Instrument, (f.bits g (f.stop g τ L i)).Finite ∧
      (f.bits g (f.stop g τ L i)).ncard = b.visible τ L i) ∧
    (f.hits g (f.stop g τ L .curvature)).Finite ∧
      ((f.hits g (f.stop g τ L .curvature)).ncard:ℝ) = b.raw τ L
  guard : ∀ᶠ i in atTop, Guard.Protects (f.weyl g (b.lead i)) ∧ Guard.Protects (f.weyl g (b.beat i))
  cost : ∀ c, moving b.a.o c (b.θ 0) b.start → ∀ t : ℕ → ℝ,
    (∀ i, t i = b.w.bit i ∨ t i = b.w.hit (b.j i)) →
    Tendsto (fun i => Precision.digits (f.weyl g (b.age (t i)))/i) atTop (𝓝 h)
  scalar : ∀ M r : ℕ → ℝ, Watch.Precision M → b.Within M →
    (∀ᶠ i in atTop, f.Handed g i (exp (-M i)) (r i)) → b.Ahead r M
  plateau : ∀ D > 0, ∃ K > 0, ∀ᶠ i in atTop, ∀ τ ∈ Icc (b.lead i) (b.beat i),
    Tilt.spread (f.signal g τ) = Spectral.ratio (f.weyl g τ) ∧
    ∀ σ, ‖σ-f.signal g τ‖ ≤ b.sharp i D →
      σ ≠ 0 ∧ |Tilt.spread σ-1-gaussMap^[i] x| ≤ b.sharp i K
  during : ∀ M τ r : ℕ → ℝ, Watch.Precision M → b.Within M →
    (∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) →
    (∀ᶠ i in atTop, |r i-(Spectral.ratio (f.weyl g (τ i))-1)| ≤ exp (-M i)) → b.Ahead r M
  absolute : ∀ c, moving b.a.o c (b.θ 0) b.start → ∀ s : ℂ, s ≠ 0 →
    ∀ (B : ℝ) (N : ℕ → Mat),
      (∀ᶠ i in atTop, Optics.weight (s • f.weyl g (b.beat i) - N i) ≤ B) →
      b.Range (Snapshot.phase ∘ N) (Snapshot.nats 0 ∘ N)
  duration : ∀ᶠ i in atTop, Span.Indicates (f.announced g i) (b.compression i) ∧
    Span.Indicates ((2:ℝ)^b.rank i) (b.compression i)
  trigger : ∀ᶠ i in atTop, 0 < f.waitTime g i ∧
    ∀ d, |d-f.waitTime g i| ≤ f.waitTime g i/4 →
      (b.beat i-b.lead i)/10 < d ∧ d < 4*(b.beat i-b.lead i)/5
  interval_guard : ∀ᶠ i in atTop, ∀ τ ∈ Icc (b.lead i) (b.beat i),
    1 < ‖f.signal g τ‖ ∧ Guard.Protects (f.weyl g τ)
  from_report : ∀ c, moving b.a.o c (b.θ 0) b.start → ∀ s : ℂ, s ≠ 0 →
    ∀ (τ L M : ℕ → ℝ) (N : ℕ → Mat), (∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) →
      (∀ᶠ i in atTop, 0 ≤ L i) →
      (∀ᶠ i in atTop, Optics.weight (s • f.weyl g (τ i) - N i) ≤ exp (L i)) →
      Watch.Precision M → Tilt.readable N L M → b.Ahead (Tilt.phase ∘ N) M
  snapshot : ∀ n c, moving b.a.o c (b.θ 0) b.start → ∀ s : ℂ, s ≠ 0 →
    ∀ (τ : ℕ → ℝ) k (N : ℕ → Mat), (∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) →
      (∀ᶠ i in atTop, Optics.weight (s • f.weyl g (τ i) - N i) ≤ exp (k*log (b.area i)^(n+1))) →
      b.Range (Tilt.phase ∘ N) (Snapshot.nats n ∘ N)
  capture : ∀ (τ : ℕ → ℝ) (B : ℝ) (N : ℕ → Mat),
    (∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i)) →
    (∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) → b.Photo τ N
  scheduled : ∀ (τ : ℕ → ℝ) (L B : ℝ) (M N : ℕ → Mat),
    (∀ᶠ i in atTop, Optics.weight (f.weyl g (b.lead i)-M i) ≤ L) →
    (∀ᶠ i in atTop, |τ i-b.lead i-wait (M i)| ≤ wait (M i)/4) →
    (∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) → b.Photo τ N
  matrix : ∀ M r : ℕ → ℝ, Watch.Precision M → b.Within M →
    (∀ᶠ i in atTop, f.Meter g i (exp (-M i)) (r i)) → b.Ahead r M

theorem Actual.readings (p : Actual g b) (hw : b.Warnings) (hx : Watch.Typical x)
    {S : Set ℝ} (hs : Watch.Regular S) (hz : x ∈ S) (f : Axes b) :
    Readings g f where
  crossings _ ht := p.encounters f ht
  transverse _ ht := p.transversality f ht
  read := p.labels f
  negative _ hi := p.anticipate f hw hi
  clocks := p.both_clocks f
  area _ hm := p.area_both f hm
  power _ hm := p.forecast f hm
  cutoff _ ht _ hh := by
    refine ⟨?_,p.bit_count f ht hh,p.passage_count f ht hh⟩
    rw [Axes.stop,(p.reached f ht hh).csInf_eq]
    exact p.reached f ht hh
  guard := p.guard_digit f
  cost _ hm _ ht := p.digits f ht hm hs hz
  scalar _ _ := p.ahead f hx
  plateau _ hd := by
    obtain ⟨K,hk,h⟩ := p.plateau hd
    exact ⟨K,hk,h.mono fun _ hi => hi f⟩
  during _ _ _ := p.during f hx
  absolute _ hm _ hs _ _ := p.fixed_resolution f hx hm hs
  duration := (p.duration f).and b.window
  trigger := p.trigger f
  interval_guard := by
    obtain ⟨_,_,h⟩ := p.safe_band
    filter_upwards [h] with i hi τ ht
    obtain ⟨he,_,hb⟩ := hi f τ ht
    exact ⟨he,by simpa only [one_smul] using hb 1 one_ne_zero⟩
  from_report _ hm _ ha _ _ _ _ := p.from_report f hx hm ha
  snapshot n _ hm _ ha _ _ _ ht hn := p.interval_snapshot n f hx hm ha ht hn
  capture _ _ _ := p.photo f hx hs hz
  scheduled _ _ _ _ _ := p.schedule f hx hs hz
  matrix _ _ := p.matrix_ahead f hx

end
end Tidal.Letter
