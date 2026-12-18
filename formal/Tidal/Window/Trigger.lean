import Tidal.Window.Duration
import Tidal.Plateau.Forecast

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Span

/-- Wait a quarter of the indicated phase times the local clock.
A two percent clock error and a further quarter of timing jitter
still put the sample strictly inside the interval. -/
def target (q T : ℝ) := (q-1)*T/4

theorem schedule {q B L W T : ℝ} (h : Indicates q B)
    (hL : 0 < L) (hw : W/L = 1-1/B) (hc : |T/L-1| ≤ 1/50) :
    0 < target q T ∧ ∀ d, |d-target q T| ≤ target q T/4 → W/10 < d ∧ d < 4*W/5 := by
  have h₁ := h.minimum
  have h₂ := h.maximum
  rw [← hw,lt_div_iff₀ hL] at h₁
  rw [← hw,div_lt_iff₀ hL] at h₂
  have hq := sub_pos.mpr h.range.1
  rw [abs_sub_le_iff,sub_le_iff_le_add,div_le_iff₀ hL,sub_le_comm,le_div_iff₀ hL] at hc
  have ht : 0 < T := lt_of_lt_of_le (mul_pos (by norm_num) hL) hc.2
  refine ⟨by unfold target; positivity,fun d hd => ?_⟩
  rw [abs_le] at hd
  unfold target at hd
  have hp := mul_pos hq hL
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hc.2 hq.le,hd.1,h₂,hp]
  linarith only [mul_le_mul_of_nonneg_left hc.1 hq.le,hd.2,h₁,hp]

end Span

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric}

namespace Axes

def announced (f : Axes b) (g : Weaver.Metric) (i : ℕ) :=
  Spectral.recover (f.signal g (b.lead i))

def waitTime (f : Axes b) (g : Weaver.Metric) (i : ℕ) :=
  Span.target (f.announced g i) (Rest.time (f.weyl g (b.lead i)))

end Axes

namespace Actual
variable (p : Actual g b)
include p

theorem duration (f : Axes b) :
    ∀ᶠ i in atTop, Span.Indicates (f.announced g i) (b.compression i) := by
  filter_upwards [b.cut_duration b.first_in
    (fun i => .inl (b.record.hit _ (b.paired_event i).1).2)] with i hi
  rw [Axes.announced,Logbook.lead,Function.comp_apply,Logbook.pulse,Function.comp_apply,
    Spectral.recover,(p.real_axis f (t := b.w.hit (b.j i)) (b.dated (b.first_in i))).1]
  exact hi

theorem trigger (f : Axes b) :
    ∀ᶠ i in atTop, 0 < f.waitTime g i ∧
      ∀ d, |d-f.waitTime g i| ≤ f.waitTime g i/4 →
        (b.beat i-b.lead i)/10 < d ∧ d < 4*(b.beat i-b.lead i)/5 := by
  have hh := p.single f (u := b.next) b.announcements (.of_forall fun i =>
    crest_le (b.chain.increasing (Nat.lt_succ_self i)) (b.record.bit (i+1)).1) 0
  have hl := (hh.limit b.announcements.late_time).2.1
  filter_upwards [p.duration f,Metric.tendsto_nhds.mp hl (1/50) (by norm_num)] with i hi hc
  rw [Real.dist_eq] at hc
  exact Span.schedule hi (sub_pos.mpr (b.lead_in i).2) (b.share_eq i) hc.le

theorem timed (f : Axes b) (hx : Watch.Typical x) {c : ℝ}
    (hm : moving b.a.o c (b.θ 0) b.start) {a : ℂ} (ha : a ≠ 0)
    {τ : ℕ → ℝ} {N : ℕ → Mat}
    (ht : ∀ᶠ i in atTop, |τ i-b.lead i-f.waitTime g i| ≤ f.waitTime g i/4)
    {B : ℝ} (hn : ∀ᶠ i in atTop, Optics.weight (a • f.weyl g (τ i)-N i) ≤ B) :
    b.Range (Tilt.phase ∘ N) (Snapshot.nats 0 ∘ N) := by
  refine p.any_instant f hx hm ha ?_ hn
  filter_upwards [p.trigger f,ht] with i hi hh
  obtain ⟨hl,hr⟩ := hi.2 _ hh
  exact ⟨by linarith only [hl,(b.in_advance i).1],by linarith only [hr,(b.in_advance i).1]⟩

end Actual

end
end Tidal.Letter
