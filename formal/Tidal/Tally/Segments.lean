import Tidal.Trim.Schedule
import Tidal.Tally.Rates
import Tidal.Cutoff.Counts
import Tidal.Polarity.Gauges

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

def passages (a : Train) (γ : ℝ → ℝ) (P : ℝ → Prop) :=
  (Cutoff.times a γ P passage).ncard

def endings (a : Train) (γ : ℝ → ℝ) (P : ℝ → Prop) :=
  (Cutoff.times a γ P finish).ncard

def start (γ : ℝ → ℝ) (w : Schedule a J) := passages a γ (· < w.bit 0)

def length (γ : ℝ → ℝ) (w : Schedule a J) (k : ℕ) :=
  passages a γ (fun t => w.bit k < t ∧ t < w.bit (k+1))

def longest (γ : ℝ → ℝ) (w : Schedule a J) (P : ℝ → Prop) :=
  Trim.longest (length γ w) (start γ w) (passages a γ P) (endings a γ P - 1)

def Law (x : ℝ) (γ : ℝ → ℝ) (w : Schedule a J) (A : ℝ → ℝ) (P : ℝ → ℝ → Prop) :=
  Trim.Result A (fun L => passages a γ (P L)) (fun L => longest γ w (P L)) ∧
  Estimate x A (fun L => endings a γ (P L))

variable (p : Cutoff.Track a γ C δ) (e : Chain a x J C) (r : Record a J γ w)
include p e r

theorem around (i k : ℕ) :
    (w.hit i < w.bit k ↔ i < J k+1) ∧ (w.bit k < w.hit i ↔ J k < i) := by
  obtain ⟨hl,hu⟩ := (r.chronology e p.full).2.2 k
  rcases le_or_gt i (J k) with hi|hi
  · have h := (w.ordered hi).trans_lt hl
    exact ⟨iff_of_true h (Nat.lt_succ_of_le hi),iff_of_false h.not_gt hi.not_gt⟩
  have h := hu.trans_le (w.ordered hi)
  exact ⟨iff_of_false h.not_gt (Nat.not_lt.mpr hi),iff_of_true h hi⟩

theorem head : start γ w = J 0+1-w.initial := by
  refine Cutoff.enumeration (f := w.hit) (fun _ ht => r.all_pass (p.launch.le.trans ht))
    (r.chronology e p.full).1 w.begin (fun i => (around p e r i 0).1)

theorem digit (k : ℕ) : length γ w k = Entropy.digit x k := by
  have he : length γ w k = J (k+1)+1-(J k+1) := by
    have hf : Cutoff.times a γ (fun t => w.bit k < t ∧ t < w.bit (k+1)) passage =
        {t | a.o.a ≤ t ∧ t < w.bit (k+1) ∧ (w.bit k < t ∧ passage (body a γ t))} := by
      ext t
      simp only [Cutoff.times,mem_ofPred_eq]
      tauto
    rw [length,passages,hf]
    refine Cutoff.enumeration (f := w.hit) (fun t ht => ?_) (r.chronology e p.full).1
      w.begin (fun i => (around p e r i (k+1)).1)
    rw [r.all_pass (p.launch.le.trans ht)]
    constructor
    · rintro ⟨hu,i,_,rfl⟩
      exact ⟨i,(around p e r i k).2.mp hu,rfl⟩
    rintro ⟨i,hi,rfl⟩
    have := first_two e k
    have := w.partialHit
    exact ⟨(around p e r i k).2.mpr hi,i,by omega,rfl⟩
  rw [he,Nat.add_sub_add_right,e.lengths]
  rfl

end
end Tidal.Tally
