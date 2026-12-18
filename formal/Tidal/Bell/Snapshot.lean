import Tidal.Bell.Rings

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter
open Grid (places display)

/-- Observe all bits and completed lengths, but only the scalar
displays of this round. No amplitude is supplied. -/
abbrev LocalRule := ∀ a d : ℕ, Tape a d → Tape a d → Option (ℕ × ℕ)

def snapshot (R a : ℕ) (M : ℝ) (X : ℝ → ℂ) (i : ℕ → Scan.Cut) :
    Tape a (places R M) :=
  ⟨fun t => Scan.word X i t,fun t => Scan.lengths X i t,
    fun t j => if t.val = a then display R j.val (Scan.phase X a) else 0⟩

def current (R : ℕ) (p : ℕ → ℝ) (P : LocalRule)
    (X Y : ℝ → ℂ) (i j : ℕ → Scan.Cut) (a : ℕ) :=
  P a _ (snapshot R a (p a) X i) (snapshot R a (p a) Y j)

def only (R : ℕ) (round : Bool) (P : Detector) : LocalRule :=
  fun a _ F H => P a (Online.latest R round F) (Online.latest R round H)

def select {a d : ℕ} (k : ℕ) (F : Tape a d) : Tape a k :=
  ⟨F.bits,F.lengths,fun t j =>
    if t.val = a then if h : j.val ≤ d then F.numbers t ⟨j.val,Nat.lt_succ_of_le h⟩ else 0 else 0⟩

/-- Run the local rule using the coarser displays already included in
the calibrated history. If a reading is unavailable, stay silent. -/
def simulate (R : ℕ) (p : ℕ → ℝ) (P : LocalRule) : Strategy := fun ε a d F H =>
  let k := places R (p a)
  if 2*log (m ε) ≤ a ∧ k ≤ d then P a k (select k F) (select k H) else none

variable {ε M Z : ℝ} {a R : ℕ} {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut}
    {P : LocalRule} {p : ℕ → ℝ}

theorem latest (R : ℕ) (round : Bool) (a : ℕ) (M : ℝ) (X : ℝ → ℂ) (i : ℕ → Scan.Cut) :
    Online.latest R round (snapshot R a M X i) = Grid.read R M round (Scan.phase X a) := by
  simp only [Online.latest,snapshot,Fin.val_last,if_true,Grid.read]

theorem extract (ha : 2*log (m ε) ≤ a) (hz : places R M ≤ places R Z) :
    select (places R M) (Tape.signal R a ε Z X i) = snapshot R a M X i := by
  unfold select Tape.signal snapshot
  congr 1
  funext t d
  have hd : d.val ≤ places R Z := (Nat.le_of_lt_succ d.isLt).trans hz
  simp only [dif_pos hd,Tape.codes]
  split
  next ht => simp only [ht,if_pos ha]
  rfl

theorem simulated (ha : 2*log (m ε) ≤ a) (hz : places R (p a) ≤ places R Z) :
    Online.run (simulate R p P) R ε Z X Y i j a = current R p P X Y i j a := by
  simp only [Online.run,simulate,if_pos (And.intro ha hz),extract ha hz,current]

def Exact (f : ℕ → Option (ℕ × ℕ)) (w : ℕ) (q : ℕ × ℕ) :=
  let a := min q.1 q.2-w
  a+w = min q.1 q.2 ∧ f a = some q ∧ ∀ b < a, f b = none

theorem simulate_first {w : ℕ} {q : ℕ × ℕ}
    (ht : a+w ≤ min q.1 q.2) (hf : current R p P X Y i j a = some q)
    (hs : ∀ b < a, current R p P X Y i j b = none)
    (hR : 1 < R) (ha : 2*log (m ε) ≤ a) (hz : p a ≤ Z) :
    Online.Timely (Online.run (Bell.simulate R p P) R ε Z X Y i j) w q := by
  have hv : places R (p a) ≤ places R Z :=
    Nat.ceil_mono ((div_le_div_of_nonneg_right hz
      (log_pos (by exact_mod_cast hR : (1:ℝ) < R)).le))
  refine ⟨_,ht,(simulated ha hv).trans hf,?_⟩
  intro b hb
  by_cases he : 2*log (m ε) ≤ b ∧ places R (p b) ≤ places R Z
  · exact (simulated he.1 he.2).trans (hs b hb)
  exact if_neg he

theorem Exact.simulate {w : ℕ} {q : ℕ × ℕ}
    (h : Exact (current R p P X Y i j) w q)
    (hR : 1 < R) (ha : 2*log (m ε) ≤ ((min q.1 q.2-w:ℕ):ℝ))
    (hz : p (min q.1 q.2-w) ≤ Z) :
    Online.Timely (Online.run (Bell.simulate R p P) R ε Z X Y i j) w q :=
  simulate_first h.1.le h.2.1 h.2.2 hR ha hz

theorem Rings.current {A C d x y : ℝ} {w : ℕ} {D : Detector}
    (h : Rings A C d 0 1 x y w D p)
    (hx : ∀ a, Alert.Value A C d 0 1 x a (Scan.phase X a))
    (hy : ∀ a, Alert.Value A C d 0 1 y a (Scan.phase Y a))
    (hR : 1 < R) (round : Bool) (i j : ℕ → Scan.Cut) :
    Exact (Bell.current R p (only R round D) X Y i j) w (gap x y,Echo.splitAt x y) := by
  have hu (a : ℕ) (ha : a+w ≤ Budget.joint x y) := h.2 a ha _ _
    (Grid.rounded hR (hx a) le_rfl round) (Grid.rounded hR (hy a) le_rfl round)
  have ha := Nat.sub_add_cancel h.1
  simp only [Exact,Bell.current,only,latest]
  refine ⟨ha,(hu _ ha.le).trans (if_pos ha),?_⟩
  intro b hb
  change b < Budget.joint x y-w at hb
  have hh : b+w < Budget.joint x y := by omega
  exact (hu _ hh.le).trans (if_neg hh.ne)

end
end Tidal.Bell
