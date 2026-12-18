import Tidal.Assembly.Delay
import Tidal.Assembly.Digital

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Crossover

/-- The full digital record through round n, including both kinds of
rounding at every available resolution. Before calibration the display
fields contain fixed zeros. -/
structure Tape (n d : ℕ) where
  bits : Fin (n+1) → Bool
  lengths : Fin n → ℕ
  numbers : Fin (n+1) → Fin (d+1) → ℤ × ℤ

namespace Tape

def codes (R n : ℕ) (ε Z : ℝ) (p : ℕ → ℝ) (i : Fin (n+1))
    (j : Fin (Grid.places R Z+1)) : ℤ × ℤ :=
  if 2*log (m ε) ≤ i.val then Grid.display R j.val (p i.val) else 0

def signal (R n : ℕ) (ε Z : ℝ) (X : ℝ → ℂ) (t : ℕ → Scan.Cut) :
    Tape n (Grid.places R Z) :=
  ⟨fun i => Scan.word X t i,fun i => Scan.lengths X t i,codes R n ε Z (Scan.phase X)⟩

def target (R n : ℕ) (ε Z x : ℝ) : Tape n (Grid.places R Z) :=
  ⟨fun i => Letter.bits x i,fun i => digit x i,codes R n ε Z (fun a => gaussMap^[a] x)⟩

end Tape

theorem Scan.Transcript.tape {R n : ℕ} {ε Z x : ℝ} {X : ℝ → ℂ}
    (h : Scan.Transcript R X x ε Z n) (t : ℕ → Scan.Cut) :
    Tape.signal R n ε Z X t = Tape.target R n ε Z x := by
  unfold Tape.signal Tape.target
  congr 1
  · exact funext fun i => (h.1 t).1 i (Nat.le_of_lt_succ i.isLt)
  · exact funext fun i => (h.1 t).2 i i.isLt
  funext i j
  unfold Tape.codes
  split
  next hi => exact h.history.1 _ (Nat.le_of_lt_succ i.isLt) hi _ (Nat.le_of_lt_succ j.isLt)
  rfl

/-- A randomized answer may put some or all of its mass on abstention. -/
structure Guess where
  mass : ℕ → ℝ
  nonneg : ∀ t, 0 ≤ mass t
  bounded : ∀ I : Finset ℕ, ∑ t ∈ I, mass t ≤ 1

def Guess.hits (P : Guess) (g k : ℕ) := ∑ t ∈ Finset.Icc (g-k) (g+k), P.mass t

/-- The forecaster may even be told the exact length split n. -/
abbrev Rule := ℝ → ∀ n d, Tape n d → Tape n d → Guess

namespace Assembly

variable {δ d C σ B η Z ε x y : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {n R g k w : ℕ} {l : S}

/-- Even at exact bit crossings, the chance of forecasting the first
bit split to within k marks is at most one half for all launches. -/
def Uncertain (N : Assembly δ d C σ u S) (P : Rule) (R w k : ℕ) (Z : ℝ) (l : S) (ε : ℝ) :=
  N.Splits l ε ∧
  ∀ c (a : Rider (Data.first d)) (b : Rider (Data.second d))
    (f : Axes (N.west l a)) (t : Axes (N.series l b ε)) j h,
    let G := ((N.model c l).world ε).g
    let n := (N.positions l ε).2-w
    let F := Tape.signal R n ε Z (f.signal G) j
    let H := Tape.signal R n ε Z (t.signal G) h
    (P ε n _ F H).hits (N.positions l ε).1 k ≤ 1/2

theorem Candidate.uncertain (h : N.Candidate R B η ε Z x y l n (n+w) g) (P : Rule)
    (hp : (P ε n _ (Tape.target R n ε Z x) (Tape.target R n ε Z y)).hits g k ≤ 1/2) :
    N.Uncertain P R w k Z l ε := by
  refine ⟨h.splits,?_⟩
  intro c a b f t j i
  obtain ⟨h₁,h₂⟩ := h.signals c a b f t
  dsimp only
  rw [h.positions]
  dsimp only
  rwa [Nat.add_sub_cancel,h₁.tape j,h₂.tape i]

end Assembly
end
end Tidal.Letter
