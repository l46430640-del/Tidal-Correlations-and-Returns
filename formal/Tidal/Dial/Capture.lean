import Tidal.Dial.Gaps
import Tidal.Dial.Time
import Tidal.Window.Trigger

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

variable {A C x B : ℝ} {b : Logbook A C x} {c : ℝ} {g : Weaver.Metric}
  {M N : ℕ → Mat} {τ : ℕ → ℝ}

def wait (N : Mat) := Span.target (Dial.q N) (Dial.time N)

def Logbook.Capture (b : Logbook A C x) (τ : ℕ → ℝ) (N : ℕ → Mat) :=
  b.Range (fun i => Dial.q (N i)-1) (fromGaps ∘ N) ∧
    ∀ D > 0, ∀ᶠ i in atTop, b.Timed i (τ i) D (N i)

namespace Actual
variable (p : Actual g b)
include p

theorem measured_time (c : ℝ) (B : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ N : Mat, Optics.weight (f.weyl g τ-N) ≤ B → b.Timed i τ D N ∧
        (Dial.fast N ↔ moving b.a.o c (b.θ 0) b.start) := by
  obtain ⟨K,_,h⟩ := p.sample_clock c hD
  filter_upwards [h,b.area_top.eventually (Selection.log_dominated 1 K),
    b.area_top.eventually (eventually_ge_atTop B)] with i hi hk hb f t ht N hn
  rw [pow_one] at hk
  apply hi f t ht N
  exact hn.trans (hb.trans (by linarith only [hk,add_one_le_exp (2*b.area i-K*log (b.area i))]))

theorem five_readings (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i))
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) : b.Capture τ N := by
  have hh (D : ℝ) (hD : 0 < D) : ∀ᶠ i in atTop, b.Timed i (τ i) D (N i) := by
    filter_upwards [p.measured_time 0 B hD,ht,hn] with i hi hτ hu using (hi f _ hτ _ hu).1
  have h := p.any_instant f hx hm (a := 1) one_ne_zero ht (B := B) (by simpa only [one_smul])
  refine ⟨h.congr ?_ ?_,hh⟩
  · filter_upwards [hh 1 one_pos] with i hi
    exact congrArg (· - 1) (same_shape _ (shape_regular _ hi.1.range.1)).symm
  filter_upwards [hh 1 one_pos] with i hi
  rw [Function.comp_apply,Function.comp_apply,fromGaps,distance_eq _ hi.1.range.1]
  rfl

theorem noisy_trigger (B : ℝ) :
    ∀ᶠ i in atTop, ∀ (f : Axes b) N, Optics.weight (f.weyl g (b.lead i)-N) ≤ B →
      0 < wait N ∧ ∀ d, |d-wait N| ≤ wait N/4 →
        (b.beat i-b.lead i)/10 < d ∧ d < 4*(b.beat i-b.lead i)/5 := by
  filter_upwards [p.measured_time 0 B one_pos,b.area_top.eventually (eventually_ge_atTop 50)]
    with i hi h₀ f N hn
  have hh := (hi f _ (left_mem_Icc.mpr (b.in_advance i).1.le) N hn).1
  apply Span.schedule hh.1 (sub_pos.mpr (b.lead_in i).2) (b.share_eq i)
  apply hh.2.1.trans
  have hp : (0:ℝ) < 50 := by norm_num
  rw [one_mul,exp_neg,exp_log (hp.trans_le h₀),one_div]
  exact inv_anti₀ hp h₀

theorem scheduled_sample (f : Axes b)
    (hl : ∀ᶠ i in atTop, Optics.weight (f.weyl g (b.lead i)-M i) ≤ B)
    (ht : ∀ᶠ i in atTop, |τ i-b.lead i-wait (M i)| ≤ wait (M i)/4) :
    ∀ᶠ i in atTop, τ i ∈ Icc (b.lead i) (b.beat i) := by
  filter_upwards [p.noisy_trigger B,hl,ht] with i hi hh ht'
  obtain ⟨h₁,h₂⟩ := (hi f _ hh).2 _ ht'
  exact ⟨by linarith only [h₁,(b.in_advance i).1],by linarith only [h₂,(b.in_advance i).1]⟩

/-- The first report sets the sampling time; its error and that of
the second report may be chosen independently and adaptively. -/
theorem noisy_timed (f : Axes b) (hx : Watch.Typical x)
    (hm : moving b.a.o c (b.θ 0) b.start) {L : ℝ}
    (hl : ∀ᶠ i in atTop, Optics.weight (f.weyl g (b.lead i)-M i) ≤ L)
    (ht : ∀ᶠ i in atTop, |τ i-b.lead i-wait (M i)| ≤ wait (M i)/4)
    (hn : ∀ᶠ i in atTop, Optics.weight (f.weyl g (τ i)-N i) ≤ B) :
    b.Capture τ N := by
  exact p.five_readings f hx hm (p.scheduled_sample f hl ht) hn

end Actual

end
end Tidal.Letter
