import Tidal.Advance.Scale

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Particle Tides Instant Spectral Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric}
  {M Y r : ℕ → ℝ} {N : ℕ → Mat}

namespace Logbook

/-- Both maximal prefixes, in units of area time rather than
the inferred precision. The next symbol is disputed in each case. -/
structure Range (b : Logbook A C x) (r M : ℕ → ℝ) : Prop where
  scale : b.Full M
  forecast : b.Ahead r M
  bits : Tendsto (fun i => common Watch.future (r i) (exp (-M i))/b.area i) atTop (𝓝 (2/h))
  lengths : Tendsto (fun i => common digit (r i) (exp (-M i))/b.area i) atTop (𝓝 (2/h))

theorem range (hp : b.Full M) (ha : b.Ahead r M) : b.Range r M := by
  have h₀ := (b.full_precision hp).top.eventually (eventually_gt_atTop 0)
  have aux {f : ℕ → ℕ} (h₁ : Tendsto (fun i => f i/M i) atTop (𝓝 (1/h))) :
      Tendsto (fun i => f i/b.area i) atTop (𝓝 (2/h)) := by
    have ht := h₁.mul hp.2
    rw [show (1:ℝ)/h*2 = 2/h by ring] at ht
    apply ht.congr'
    filter_upwards [h₀] with i hi
    exact div_mul_div_cancel₀ hi.ne'
  exact ⟨hp,ha,aux ha.bits,aux ha.lengths⟩

end Logbook

theorem Actual.full_reading (p : Actual g b) (f : Axes b) (hx : Watch.Typical x)
    (hr : ∀ a, r a = ratio (f.weyl g (b.lead a))-1 ∨ r a = ratio (f.weyl g (b.beat a))-1) :
    b.Range r (Snapshot.budget 0 ∘ b.area) := by
  have hh : b.Full (Snapshot.budget 0 ∘ b.area) := b.automatic 0 one_pos (by
    filter_upwards [b.era.late_time.eventually (eventually_ge_atTop 1)] with i hi
    rw [sub_self,abs_zero,one_mul]
    exact log_nonneg hi)
  refine Logbook.range hh (p.ahead f hx (b.full_precision hh) hh.1 (.of_forall fun i => ?_))
  right; right
  rcases hr i with h|h
  · left; rw [h,sub_self,abs_zero]; exact (exp_pos _).le
  right; rw [h,sub_self,abs_zero]; exact (exp_pos _).le

/-- The precision and the central value are computed from N alone.
The fixed units, absolute error envelope and true area time are
absent from this rule. -/
theorem Actual.snapshot (p : Actual g b) (n : ℕ) (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) {s : ℂ} (hs : s ≠ 0) {k : ℝ}
    (hn : ∀ᶠ i in atTop, Optics.weight (s • f.weyl g (b.beat i) - N i) ≤
      exp (k*log (b.area i)^(n+1))) :
    b.Range (Snapshot.phase ∘ N) (Snapshot.nats n ∘ N) := by
  obtain ⟨hh,he⟩ := Snapshot.absolute n (p.area_both f hm).1 hs hn
  refine Logbook.range hh (p.matrix_ahead f hx (b.full_precision hh) hh.1 ?_)
  filter_upwards [he] with i hi
  obtain ⟨D,hd,hu⟩ := hi
  exact Or.inr ⟨D,hd,hu⟩

theorem Actual.fixed_resolution (p : Actual g b) (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) {s : ℂ} (hs : s ≠ 0) {B : ℝ}
    (hn : ∀ᶠ i in atTop, Optics.weight (s • f.weyl g (b.beat i) - N i) ≤ B) :
    b.Range (Snapshot.phase ∘ N) (Snapshot.nats 0 ∘ N) := by
  refine p.snapshot 0 f hx hm hs (k := 1) ?_
  filter_upwards [hn,b.era.late_time.eventually (eventually_ge_atTop B),
    b.era.late_time.eventually (eventually_gt_atTop 0)] with i hi he hp
  rw [one_mul,pow_one,exp_log (show 0 < b.area i from hp)]
  exact hi.trans he

end
end Tidal.Letter
