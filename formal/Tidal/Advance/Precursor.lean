import Tidal.Advance.Alphabet

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! A forecast for a single sweep, formulated on the observer's clock. -/

variable {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

/-- Positive markers strictly between two observed negative crossings. -/
def Axes.upcoming (f : Axes b) (g : Weaver.Metric) (r s : ℝ) :=
  {t | t ∈ Ioo r s ∧ (f.signal g t).im = 0 ∧ 1 < (f.signal g t).re}

namespace Actual
variable (h : Actual g b) (f : Axes b)
include h

theorem between_pulses {t : ℝ} {i : ℕ} :
    t ∈ f.upcoming g (b.pulse i) (b.pulse (i+1)) ↔ ∃ k, i = b.j k ∧ t = b.beat k := by
  constructor
  · rintro ⟨ht,hs⟩
    have hr : t ∈ b.life :=
      ⟨(b.hit_in i).1.trans ht.1.le,ht.2.trans (b.hit_in (i+1)).2⟩
    obtain ⟨k,rfl⟩ := (h.encounters f hr).1.mp hs
    obtain ⟨_,ha,hb⟩ := b.paired_event k
    exact ⟨k,le_antisymm (Nat.le_of_lt_succ (b.pulses_strict.lt_iff_lt.mp (ht.1.trans hb)))
      (Nat.le_of_lt_succ (b.pulses_strict.lt_iff_lt.mp (ha.trans ht.2))),rfl⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨b.in_advance k,(h.encounters f (b.beat_in k)).1.mpr ⟨_,rfl⟩⟩

theorem anticipate (hw : b.Warnings) {i : ℕ} (hi : b.w.initial ≤ i) :
    let s := f.upcoming g (b.pulse i) (b.pulse (i+1))
    let a := (f.signal g (b.pulse i)).re
    (a < -4 ↔ s.Nonempty) ∧ s.Subsingleton ∧
      ∀ t ∈ s, (a < -27 ↔ 27/2 < (f.signal g t).re) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have ha := ((h.encounters f (b.hit_in i)).2.mpr ⟨_,hi,rfl⟩).1
    have he := h.notice_all f hw (b.hit_in i)
    rw [Axes.notice, and_iff_right ha] at he
    rw [he]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨_,(h.between_pulses f).mpr ⟨k,b.pulses_strict.injective hk,rfl⟩⟩
    rintro ⟨_,ht⟩
    obtain ⟨k,rfl,_⟩ := (h.between_pulses f).mp ht
    exact ⟨k,rfl⟩
  · intro t ht s hs
    obtain ⟨k,rfl,rfl⟩ := (h.between_pulses f).mp ht
    obtain ⟨j,he,rfl⟩ := (h.between_pulses f).mp hs
    rw [b.chain.increasing.injective he]
  intro t ht
  obtain ⟨k,rfl,rfl⟩ := (h.between_pulses f).mp ht
  exact (h.earlier_bit f hw k).symm.trans (h.labels f k).1

end Actual

end
end Tidal.Letter
