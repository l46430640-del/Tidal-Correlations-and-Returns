import Tidal.Cluster.Block
import Tidal.Spelling.Tally
import Tidal.Pattern.Write

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open Spelling (tally)
open scoped Classical ENNReal

/-- The first w+1 digits are large, through the length split.
Afterwards allocate large digits exactly to the prescribed ones. -/
def stencil (w : ℕ) (v : ℕ → Bool) (i : ℕ) :=
  if i ≤ w then true else v (i-(w+1))

variable {v : ℕ → Bool} {w s a p : ℕ} {x : ℝ}

theorem stencil_end (w : ℕ) (ht : s = 0 ∨ v (s-1) = true) :
    tally (stencil w v) (w+s) = w+tally v s ∧ stencil w v (w+s) = true := by
  have h (n) (hn : n ≤ w+1) : tally (stencil w v) n = n :=
    (Spelling.tally_eq (v := fun _ => true) (fun i hi => if_pos (by omega))).trans
      (Spelling.tally_true _)
  cases s with
  | zero => simp [h w (by omega),stencil,show tally v 0 = 0 by simp [tally]]
  | succ s =>
    have hv : v s = true := by simpa using ht
    have he (i) : stencil w v (w+1+i) = v i := by
      simp [stencil,show ¬ w+1+i ≤ w by omega]
    rw [show w+s.succ = w+1+s by omega,Spelling.tally_add,h _ le_rfl,
      funext he,he,hv,Spelling.tally_next,hv,if_pos rfl]
    exact ⟨by omega,rfl⟩

theorem Block.start (h : Block (stencil w v) x a p) (hp : a < p) :
    5 ≤ digit x a :=
  h.large ⟨le_rfl,hp⟩ (by simp [stencil])

theorem Block.split (h : Block (stencil w v) x a p) (hp : a+w < p) :
    5 ≤ digit x (a+w) :=
  h.large ⟨Nat.le_add_right ..,hp⟩ (by simp [stencil])

theorem Block.letter (h : Block (stencil w v) x a p) (hx : Base x)
    {i : ℕ} (hi : a+w+1+i < p) : Letter.bits x (a+w+1+i) = v i := by
  have he := h.word _ ⟨show a ≤ a+w+1+i by omega,hi⟩
  rw [stencil,if_neg (by omega),show a+w+1+i-a-(w+1) = i by omega,allowed] at he
  split at he
  · rename_i hv
    exact (Pattern.digit_true hx (by omega)).trans hv.symm
  rename_i hv
  rw [Echo.rule hx,he,Bool.eq_false_iff.mpr hv]
  simp [Echo.letter]

end
end Tidal.Cluster
