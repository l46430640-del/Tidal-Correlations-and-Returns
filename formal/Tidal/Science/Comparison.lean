import Tidal.Science.Observers

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Comparisons are expressions in the observed bits and in counts
of crossings between successive bits. Offsets are event counts. -/

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}
variable (b : Logbook A C x) (c : Logbook A C y)

def frequency (i j : Bool) (a d n : ℕ) :=
  (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    if b.word (k+a) = i ∧ c.word (k+d) = j then (1:ℝ) else 0

def unequal (n : ℕ) :=
  (∑ k ∈ Finset.range n, if b.word k ≠ c.word k then (1:ℝ) else 0)/n

def first (b : Logbook A C x) (c : Logbook A C y) :=
  sInf {i | b.word i ≠ c.word i}

def deleted (s t : Ranks.Alignment) (N : ℕ) :=
  (∑ k ∈ Finset.range (s N).card,
    if b.word (indices N (s N) k) ≠ c.word (indices N (t N) k) then (1:ℝ) else 0)/(s N).card

def segment (s t : Ranks.Alignment) (N i : ℕ) (k : ℕ) :=
  let f := indices N (s N)
  let g := indices N (t N)
  fun r : Fin k => ((b.length (f (i+r)),b.word (f (i+r))),
    (c.length (g (i+r)),c.word (g (i+r))))

theorem bit_iff (x : ℝ) (i : Bool) : bit x = i ↔ x ∈ cell i := by
  cases i
  · exact decide_eq_false_iff_not
  exact decide_eq_true_iff

theorem frequency_eq (i j : Bool) (a d : ℕ) :
    frequency b c i j a d = freq (cell i) (cell j) (gaussMap^[a] x) (gaussMap^[d] y) := by
  funext n
  simp only [frequency,b.word_eq,c.word_eq,bits,bit_iff,Function.iterate_add_apply,freq]

theorem unequal_eq : unequal b c = fraction x y := by
  funext n
  rw [unequal,b.word_eq,c.word_eq]
  rfl

theorem first_eq : first b c = gap x y := by rw [first,b.word_eq,c.word_eq]; rfl

theorem deleted_eq (s t : Ranks.Alignment) (N : ℕ) :
    deleted b c s t N = matched mismatch (x,y) N (s N) (t N)/(s N).card := by
  rw [deleted,b.word_eq,c.word_eq]
  rfl

theorem segment_eq (s t : Ranks.Alignment) (N i k : ℕ) :
    segment b c s t N i k = survivors (Deviation.record k) (x,y) s t N i := by
  rw [segment,b.digits,c.digits,b.word_eq,c.word_eq]
  rfl

theorem diagonal_frequency (h : Diagonal x) (d : Logbook A C x) (i j : Bool) :
    Tendsto (frequency b d i j 0 0) atTop (𝓝 (if i = j then 1/2 else 0)) := by
  rw [frequency_eq]
  exact h i j

namespace PairData
variable (p : PairData x y)
include p

theorem product (a d : ℕ) (i j : Bool) :
    Tendsto (frequency b c i j a d) atTop (𝓝 (1/4)) := by
  rw [frequency_eq]
  exact p.joint.joint.1 a d i j

theorem mismatches {s t : Ranks.Alignment} (hs : Matching s t) :
    Tendsto (unequal b c) atTop (𝓝 (1/2)) ∧
    Tendsto (deleted b c s t) atTop (𝓝 (1/2)) := by
  rw [unequal_eq]
  exact ⟨p.joint.half,(p.joint.deleted s t hs).congr fun _ => (deleted_eq b c s t _).symm⟩

theorem windows {s t : Ranks.Alignment} (hs : Matching s t) (k : ℕ)
    (F : (Fin k → (ℕ × Bool) × ℕ × Bool) → ℝ) {M : ℝ} (hf : ∀ w, |F w| ≤ M) :
    Tendsto (fun N => (∑ i ∈ Finset.range (s N).card, F (segment b c s t N i k))/(s N).card)
      atTop (𝓝 (∫ q, F (readout (Deviation.record k) q) ∂invariant)) := by
  simp only [segment_eq]
  exact p.joint.windows k s t hs F _ hf

end PairData

end
end Tidal.Letter
