import Tidal.Advance.Measurement

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! Sharp guaranteed prefixes of two records from a single noisy
crossing. For the bits we skip the one already announced; for the
era lengths we start with the very next complete era. -/

open Watch

variable {x A C : ℝ} {M r : ℕ → ℝ}

def Guaranteed {ι : Type} (F : ℝ → ℕ → ι) (Y : ℕ → ℕ → ι)
    (r M : ℕ → ℝ) :=
  ∀ᶠ a in atTop, let e := exp (-M a)
    let n := common F (r a) e
    n ∈ disputed F (r a) e ∧ ∀ z ∈ input (r a) e, ∀ i < n, F z i = Y a i

namespace Logbook
variable (b : Logbook A C x)

def Predicts (r M : ℕ → ℝ) :=
  Guaranteed Watch.future (fun a i => b.word (a+(i+1))) r M ∧
  Guaranteed digit (fun a i => b.length (a+i)) r M

theorem both (hx : Watch.Typical x) (hm : Precision M) (hr : Accurate x M r) :
    b.Predicts r M := by
  constructor
  · filter_upwards [hx.full hm hr bit_read] with a ha
    refine ⟨ha.1,fun z hz i hi => ?_⟩
    rw [ha.2 z hz i hi,b.word_eq,bits,Watch.future,add_comm a,← Function.iterate_add_apply]
  filter_upwards [hx.full hm hr digit_read] with a ha
  refine ⟨ha.1,fun z hz i hi => ?_⟩
  rw [ha.2 z hz i hi,b.digits,digit,digit,add_comm a,← Function.iterate_add_apply]

theorem decimal_forecast (hx : Watch.Typical x)
    (hr : ∀ᶠ i in atTop, b.Reported i (1/10^(i+1)) (r i)) :
    b.Predicts r decimal ∧
    Tendsto (fun i => common Watch.future (r i) (1/10^(i+1))/((i:ℝ)+1))
      atTop (𝓝 (log 10/h)) ∧
    Tendsto (fun i => common digit (r i) (1/10^(i+1))/((i:ℝ)+1))
      atTop (𝓝 (log 10/h)) := by
  have he := b.decimal_accuracy hr
  exact ⟨b.both hx decimal_precision he,hx.decimals bit_read he,hx.decimals digit_read he⟩

theorem fine_forecast {a : ℝ} {S : Set ℝ} (hs : Watch.Regular S) (hS : x ∈ S)
    (hx : Watch.Typical x) (ha : 0 < a) (hu : a < h) (hm : Precision M)
    (hl : ∀ᶠ i in atTop, M i ≤ exp (a*(i+1:ℝ)))
    (hr : ∀ᶠ i in atTop, b.Reported i (exp (-M i)) (r i)) :
    b.Predicts r M ∧
    Tendsto (fun i => common Watch.future (r i) (exp (-M i))/M i) atTop (𝓝 (1/h)) ∧
    Tendsto (fun i => common digit (r i) (exp (-M i))/M i) atTop (𝓝 (1/h)) := by
  have he := b.fine_accuracy hs hS ha hu hm hl hr
  exact ⟨b.both hx hm he,hx.prediction hm bit_read he,hx.prediction hm digit_read he⟩

end Logbook

theorem Actual.reports {g : Weaver.Metric} {b : Logbook A C x} (p : Actual g b)
    (f : Axes b) (i : ℕ) (ε z : ℝ) :
    b.Reported i ε z ↔
      (∃ u, |u+(f.signal g (b.lead i)).re| ≤ ε*(-(f.signal g (b.lead i)).re) ∧
        z = Tube.phaseP u) ∨
      (∃ v, |v-(f.signal g (b.beat i)).re| ≤ ε*(f.signal g (b.beat i)).re ∧
        z = Tube.phaseE v) := by
  obtain ⟨_,he,hl⟩ := p.precursor f i
  rw [Logbook.Reported,he,hl]
  simp only [Logbook.lead,Function.comp_apply,sub_neg_eq_add]

end
end Tidal.Letter
