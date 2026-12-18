import Tidal.Advance.Budget

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

namespace Logbook
variable {A C x : ℝ} (b : Logbook A C x) {M r : ℕ → ℝ}

def phaseAt (t : ℝ) := recover (S (body b.a b.θ t)) - 1

theorem sharp_early (h : b.Within M) :
    ∀ᶠ i in atTop, let y := gaussMap^[i] x
      |b.P i + Pencil.hit ((1+y)^2)| ≤ exp (-M i)/10 ∧
      |b.phaseAt (b.w.hit (b.j i)) - y| ≤ exp (-M i)/10 := by
  filter_upwards [b.capacity h b.announcements] with i he
  have hp := (b.record.hit _ (b.paired_event i).1).2
  change |recover (S (body b.a b.θ (b.w.hit (b.j i))))-_|
    + |discrepancy (body b.a b.θ (b.w.hit (b.j i))) (Shadow.q b.a.r (b.j i))| ≤ _ at he
  rw [discrepancy,if_pos hp,b.chain.rank] at he
  dsimp only [P,number,phaseAt]
  rw [neg_add_eq_sub,abs_sub_comm,sub_sub]
  exact ⟨(le_add_of_nonneg_left (abs_nonneg _)).trans he,
    (le_add_of_nonneg_right (abs_nonneg _)).trans he⟩

theorem sharp_late (h : b.Within M) :
    ∀ᶠ i in atTop, let y := gaussMap^[i] x
      |b.E i - Pencil.era ((1+y)^2)| ≤ exp (-M i)/10 ∧
      |b.phaseAt (b.w.bit i) - y| ≤ exp (-M i)/10 := by
  filter_upwards [b.capacity h b.era] with i he
  have hp := (b.record.bit i).2
  have hn : ¬ passage (body b.a b.θ (b.w.bit i)) := fun ha =>
    (zero_lt_one.trans hp.2).not_gt ha.2
  change |recover (S (body b.a b.θ (b.w.bit i)))-_|
    + |discrepancy (body b.a b.θ (b.w.bit i)) (Shadow.q b.a.r (b.j i))| ≤ _ at he
  rw [discrepancy,if_neg hn,if_pos hp,b.chain.rank] at he
  dsimp only [E,number,phaseAt]
  rw [sub_sub]
  exact ⟨(le_add_of_nonneg_left (abs_nonneg _)).trans he,
    (le_add_of_nonneg_right (abs_nonneg _)).trans he⟩

end Logbook

end
end Tidal.Letter
