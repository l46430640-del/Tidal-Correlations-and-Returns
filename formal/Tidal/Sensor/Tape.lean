import Tidal.Scan.Average
import Tidal.Sensor.Reading

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX

/-- A reading and a nonnegative lag for each requested era. The same
reading may supply several successive requests. -/
structure Tape where
  lag : ℕ → ℕ
  matrix : ℕ → Mat

variable {A C x η B : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {m n : ℕ}
namespace Tape

def phase (w : Tape) (i : ℕ) := gaussMap^[w.lag i] (Dial.q (w.matrix i)-1)
def bits (w : Tape) (i : ℕ) := Deviation.bit (w.phase i)
def lengths (w : Tape) (i : ℕ) := ⌊1/w.phase i⌋₊

def Covers (w : Tape) (η B : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (m n : ℕ) :=
  ∀ i, w.lag i ≤ n ∧ ∃ j ≥ m, j + w.lag i = m+i ∧ Weighted η B b g j (w.matrix i)

def stride (n : ℕ) (M : ℕ → Mat) : Tape :=
  ⟨fun i => i % (n+1), fun i => M (i/(n+1))⟩

theorem regularly {M : ℕ → Mat} (h : ∀ k, Weighted η B b g (m+(n+1)*k) (M k)) :
    (stride n M).Covers η B b g m n := by
  intro i
  refine ⟨Nat.le_of_lt_succ (Nat.mod_lt i (Nat.succ_pos n)),
    m+(n+1)*(i/(n+1)),Nat.le_add_right ..,?_,h _⟩
  rw [add_assoc,stride,add_comm ((n+1)*_),Nat.mod_add_div]

variable {L : ℕ → ℕ} {w : Tape}

def Samples (w : Tape) (η B : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (m : ℕ) (L : ℕ → ℕ) :=
  ∀ i, ∃ j ≥ m, j + w.lag i = m+i ∧ w.lag i ≤ L j ∧ Weighted η B b g j (w.matrix i)

theorem Covers.samples (h : w.Covers η B b g m n) (hl : ∀ j ≥ m, n ≤ L j) :
    w.Samples η B b g m L := by
  intro i
  obtain ⟨hi,j,hj,he,hh⟩ := h i
  exact ⟨j,hj,he,hi.trans (hl _ hj),hh⟩

theorem Samples.recovers (h : w.Samples η B b g m L)
    (he : ∀ j ≥ m, ∀ N, Weighted η B b g j N → Decodes b j (L j) (Dial.q N-1)) :
    w.bits = Scan.tail m b.word ∧ w.lengths = Scan.tail m b.length := by
  have hh (i) : w.bits i = b.word (m+i) ∧ w.lengths i = b.length (m+i) := by
    obtain ⟨j,hj,h₀,hl,h₁⟩ := h i
    have hd := (he j hj _ h₁).2 (w.lag i) hl
    rw [h₀] at hd
    exact hd
  exact ⟨funext fun i => (hh i).1,funext fun i => (hh i).2⟩

theorem Covers.recovers (h : w.Covers η B b g m n)
    (he : ∀ j ≥ m, ∀ N, Weighted η B b g j N → Decodes b j n (Dial.q N-1)) :
    w.bits = Scan.tail m b.word ∧ w.lengths = Scan.tail m b.length :=
  (h.samples (L := fun _ => n) fun _ _ => le_rfl).recovers he

end Tape
end Sensor

namespace Sensor

theorem Tape.available {A C x : ℝ} (η B : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (m n : ℕ) :
    ∃ M, (Tape.stride n M).Covers η B b g m n := by
  let f := Axes.standard b
  exact ⟨fun k => f.weyl g (b.lead (m+(n+1)*k)),Tape.regularly fun k =>
    Weighted.exact _ _ _ f (b.stamp_in .early _)⟩

end Sensor

end
end Tidal.Letter
