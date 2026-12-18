import Tidal.Dial.Universal

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

open Entropy
variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}
  {τ : ℕ → ℝ} {M N : ℕ → Mat}

theorem log_length {f m : ℕ → ℝ} (ha : Tendsto (fun i => log (m i)/i) atTop (𝓝 h))
    (hf : Tendsto (fun i => f i/m i) atTop (𝓝 (1/h))) :
    Tendsto (fun i => log (f i)/i) atTop (𝓝 h) := by
  have hp := one_div_pos.mpr hpos
  have hd := ha.add ((hf.log hp.ne').div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hd
  apply hd.congr'
  filter_upwards [hf.eventually_const_lt hp] with i hi
  have hm : m i ≠ 0 := by intro h'; rw [h',div_zero] at hi; exact lt_irrefl _ hi
  have ht : f i ≠ 0 := by intro h'; rw [h',zero_div] at hi; exact lt_irrefl _ hi
  rw [log_div ht hm,← add_div,add_sub_cancel]

namespace Logbook

def horizon {Z : Type} (F : ℝ → ℕ → Z) (N : Mat) :=
  Watch.common F (Dial.q N-1) (exp (-effort N))

structure Photo (b : Logbook A C x) (τ : ℕ → ℝ) (N : ℕ → Mat) : Prop where
  timed : ∀ D > 0, ∀ᶠ i in atTop, b.Timed i (τ i) D (N i)
  branch : ∀ c, ∀ᶠ i in atTop, Dial.fast (N i) ↔ moving b.a.o c (b.θ 0) b.start
  forecast : b.Ahead (fun i => Dial.q (N i)-1) (effort ∘ N)
  bits : Tendsto (fun i => log (horizon Watch.future (N i))/i) atTop (𝓝 h)
  lengths : Tendsto (fun i => log (horizon digit (N i))/i) atTop (𝓝 h)
  full : ∀ c, moving b.a.o c (b.θ 0) b.start → b.Capture τ N

end Logbook

namespace Actual
variable (p : Actual g b) {L B : ℝ}
include p

theorem photo (f : Axes b) (hx : Watch.Typical x)
    {S : Set ℝ} (hr : Watch.Regular S) (hz : x ∈ S)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) :
    b.Photo τ N := by
  obtain ⟨hf,hg,_⟩ := p.universal f hx hr hz ht (r := 1) one_lt_two (N := N) (by
    filter_upwards [hn,b.area_top.eventually (eventually_ge_atTop B)] with i hi hh
    rw [one_mul]
    exact hi.trans (hh.trans (by linarith only [add_one_le_exp (b.area i)])))
  refine ⟨?_,?_,hf,log_length hg hf.bits,log_length hg hf.lengths,
    fun _ hm => p.five_readings f hx hm ht hn⟩
  · intro D hD
    filter_upwards [p.measured_time 0 B hD,ht,hn] with i hi h₀ he using (hi f _ h₀ _ he).1
  intro c
  filter_upwards [p.measured_time c B one_pos,ht,hn] with i hi h₀ he using (hi f _ h₀ _ he).2

theorem schedule (f : Axes b) (hx : Watch.Typical x)
    {S : Set ℝ} (hr : Watch.Regular S) (hz : x ∈ S)
    (hl : ∀ᶠ i in atTop, Optics.weight (f.weyl g (b.lead i)-M i) ≤ L)
    (ht : ∀ᶠ i in atTop, |τ i-b.lead i-wait (M i)| ≤ wait (M i)/4)
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) :
    b.Photo τ N := by
  exact p.photo f hx hr hz (p.scheduled_sample f hl ht) hn

end Actual

end
end Tidal.Letter
