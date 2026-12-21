import Tidal.Balance.Order

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

/-- A word with a specified set of allowed continuations. -/
def post (v : ℕ → Bool) (s : ℕ) (A : Set ℝ) :=
  spell v s ∩ gaussMap^[s] ⁻¹' A

def color (b : Bool) := {x | bit x = b}
def follow (b : Bool) := if b then color false else univ
def shift (v : ℕ → Bool) (i : ℕ) := v (i+1)
def line (j : ℕ) (b : Bool) := post alternating (2*j-1) (follow b)

variable {v : ℕ → Bool} {A B : Set ℝ} {n s j : ℕ} {a b : Bool} {c : ℝ}

theorem color_meas (b : Bool) : MeasurableSet (color b) := measurableSet_eq_fun mbit measurable_const

theorem follow_meas (b : Bool) : MeasurableSet (follow b) := by
  cases b
  · exact MeasurableSet.univ
  exact color_meas _

theorem post_meas (v : ℕ → Bool) (s : ℕ) (ha : MeasurableSet A) : MeasurableSet (post v s A) :=
  (Fresh.measurable_spell v s).inter ((measurable_gaussMap.iterate s) ha)

theorem post_zero (v : ℕ → Bool) (A : Set ℝ) : post v 0 A = A := by
  simp [post,spell]

theorem post_all (v : ℕ → Bool) (s : ℕ) : post v s univ = spell v s := by
  simp [post]

theorem post_cons (v : ℕ → Bool) (n : ℕ) (A : Set ℝ) :
    post v (n+1) A = prepend (v 0) (post (shift v) n A) := by
  rw [post,Fresh.cons,Function.iterate_succ]
  ext x
  exact and_assoc

theorem head (v : ℕ → Bool) (hn : 0 < n) (A : Set ℝ) :
    ∀ x ∈ post v n A, bit x = v 0 := fun _ hx => hx.1 0 hn

theorem line_meas (j : ℕ) (b : Bool) : MeasurableSet (line j b) :=
  post_meas _ _ (follow_meas b)

theorem line_eq (hj : 0 < j) (b : Bool) :
    line j b = spell alternating (2*j-1+if b then 1 else 0) := by
  cases b
  · exact post_all ..
  simp only [line,post,follow,if_true]
  rw [Spelling.spell_add alternating (2*j-1) 1]
  have he : spell (fun i => alternating (2*j-1+i)) 1 = color false := by
    rw [Fresh.cons,show alternating (2*j-1+0) = false by
      rw [Spelling.alternating,decide_eq_false_iff_not]; omega]
    ext
    simp [spell,color]
  rw [he]

theorem line_step (hj : 0 < j) (b : Bool) :
    line (j+1) b = prepend true (prepend false (line j b)) := by
  rw [line,show 2*(j+1)-1=2*j-1+1+1 by omega,post_cons,post_cons]
  have he : shift (shift alternating) = alternating := by
    ext i
    simp [shift,Spelling.alternating,show i+1+1=i+2 by omega]
  rw [he]
  rfl

private def top (a : Bool) (j : ℕ) (b : Bool) :=
  if a then line j b else prepend false (line j b)

private theorem top_head (a : Bool) (hj : 0 < j) (b : Bool) :
    MeasurableSet (top a j b) ∧ ∀ x ∈ top a j b, bit x = a := by
  cases a
  · exact ⟨measurable _ (line_meas ..),fun _ hx => hx.1⟩
  exact ⟨line_meas ..,head alternating (by omega : 0 < 2*j-1) _⟩

private theorem improve (a d : Bool) (hj : 0 < j) (b : Bool) :
    Below (prepend a (top d j b)) (top a ((if a then 1 else 0)+j) b) := by
  cases a <;> cases d <;> simp only [top,Bool.false_eq_true,if_false,if_true,
    zero_add,Nat.one_add]
  · exact skip (line_meas ..)
  · exact Below.mono Subset.rfl
  · rw [line_step hj]
    exact Below.mono Subset.rfl
  rw [line_step hj,line_eq hj,show 2*j-1+(if b then 1 else 0) =
    2*j-2+(if b then 1 else 0)+1 by split <;> omega,Fresh.cons]
  exact fun t ht => prefer ht _ _

theorem tally_cons (v : ℕ → Bool) (n : ℕ) :
    tally v (n+1) = (if v 0 then 1 else 0) + tally (shift v) n := by
  simp only [shift,tally,Finset.sum_range_succ',add_comm]
  rfl

theorem last_pos (hv : v n = true) : 0 < tally v (n+1) := by
  rw [Spelling.tally_next,hv,if_pos rfl]
  omega

private theorem best (hv : v n = true) (b : Bool) :
    Below (post v (n+1) (follow b)) (top (v 0) (tally v (n+1)) b) := by
  induction n generalizing v with
  | zero =>
    rw [tally_cons,hv,if_pos rfl,show tally (shift v) 0 = 0 by simp [tally],
      post_cons,post_zero]
    simp only [top,if_true,line,show 2*(1+0)-1=0+1 by decide,post_cons,post_zero,hv]
    exact Below.mono Subset.rfl
  | succ n ih =>
    have hh : shift v n = true := hv
    have ht := top_head (shift v 0) (last_pos hh) b
    rw [tally_cons,post_cons]
    exact ((ih hh).extend (v 0) (post_meas _ _ (follow_meas _)) ht.1
      (head _ (by omega : 0 < n+1) _) ht.2).trans (improve _ _ (last_pos hh) _)

/-- The same alternating record is extremal with or without the extra zero. -/
theorem extremal (h₀ : v 0 = true) (hv : v n = true) (b : Bool) :
    Below (post v (n+1) (follow b)) (line (tally v (n+1)) b) := by
  simpa only [top,h₀,if_true] using best hv b

theorem extend (hv : v n = true) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hc : 0 ≤ c) (he : ∀ p ∈ I, load (ray p) (prepend true A) ≤
      c*load (ray p) (prepend true B)) :
    ∀ p ∈ I, load (ray p) (post v (n+1) A) ≤ c*load (ray p) (post v (n+1) B) := by
  induction n generalizing v with
  | zero => rwa [post_cons,post_cons,post_zero,post_zero,hv]
  | succ n ih =>
    rw [post_cons v,post_cons v]
    exact compare (post_meas _ _ hA) (post_meas _ _ hB)
      (head _ (by omega : 0 < n+1) _) (head _ (by omega : 0 < n+1) _)
      hc (ih (v := shift v) hv)

end
end Tidal.Balance
