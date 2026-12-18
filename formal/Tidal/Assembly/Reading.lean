import Tidal.Assembly.Copies
import Tidal.Assembly.LogCost
import Tidal.Alternation.Record

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

def FromBits (b : ℕ → Bool) := Spelling.Reads b ∧ Alternation.Record b

/-- Either observer can infer the coefficient of log(1/error)
from a single sequence of bits without recording era lengths. -/
def Readout (N : Assembly δ d C σ u S) :=
  ∀ c (l m : S), let g := ((N.model c l).world (m.val-l)).g
    (∀ x (f : Axes (N.west l x)) j, FromBits (Scan.word (f.signal g) j)) ∧
    (∀ y (f : Axes (N.east m y)) j, FromBits (Scan.word (f.signal g) j))

private theorem reads {x y : ℝ} (h : PairData x y) : Spelling.Reads (bits x) :=
  Spelling.recover (p := (x,y)) h.joint

theorem Aligned.readout (h : N.Aligned w)
    (hr : ∀ l : S, Alternation.Record (bits (Selection.record u l))) : N.Readout := by
  intro c l m g
  constructor
  · intro x f j
    obtain ⟨_,_,ht⟩ := (N.model c l).selection.law.exists
    rw [show Scan.word (f.signal g) j = _ from ((h.west c l x (m.val-l)).scan f j).1]
    exact ⟨reads ht,hr l⟩
  intro y f j
  obtain ⟨_,_,ht⟩ := (N.model c m).selection.law.exists
  rw [show Scan.word (f.signal g) j = _ from ((h.east c l m y).scan f j).1]
  exact ⟨reads ht,hr m⟩

theorem measured_cost {R a : ℕ} {ρ : ℝ} {b : ℕ → Bool}
    (h : N.Slope) (hb : Spelling.Reads b) (hR : 1 < R)
    (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    |N.cost R a ρ-2*a-2*log (1/ρ)/limUnder atTop (Spelling.measuredRate b)| ≤ 2.7 := by
  rw [hb.2.1.limUnder_eq]
  exact h.estimate hR hρ

/-- The longest alternating string in the first N bits removes the
need to estimate frequencies and then take a second limit. -/
theorem longest_cost {R w : ℕ} {α : ℝ} {b : ℕ → Bool}
    (h : N.Slope) (hb : FromBits b) (hR : 1 < R)
    (hα : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ κ : ℝ, Tendsto (fun n : ℕ => log n/Alternation.longest b n) atTop (𝓝 κ) ∧
      N.cost R w α-2*w-2*log (1/α)/κ ∈ Icc (-1.51:ℝ) 2.7 := by
  obtain ⟨hl,hu⟩ := h.uniform (w := w) hR hα
  refine ⟨_,hb.2.2,?_⟩
  rw [mul_div_assoc]
  constructor <;> linarith only [(le_max_right _ _).trans hl,hu]

end
end Tidal.Letter.Assembly
