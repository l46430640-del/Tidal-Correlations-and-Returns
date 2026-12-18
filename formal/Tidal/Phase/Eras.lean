import Tidal.Phase.Shadow

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn

/-! Reading the Gauss digits and the rank of the last passage from
the actual right-branch tests. Counting starts at any chosen zero. -/

def q (r : ℕ → ℝ) (i : ℕ) := 1 / phase r i

namespace Regular
variable {r : ℕ → ℝ} (h : Regular r)
include h

theorem reciprocal (i : ℕ) :
    q r i = 1 + if r i ≤ 1/2 then q r (i+1) else phase r (i+1) := by
  have hx := (h.exactPhase (i+1)).1
  simp only [q,recurrence r i,inv]
  split <;> field_simp
  ring

theorem run (i m : ℕ) (hl : ∀ k < m, r (i+k) ≤ 1/2) :
    q r i = m + q r (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun k hk => hl _ (by omega)), h.reciprocal (i+m), if_pos (hl m (by omega)),
      Nat.cast_succ, ← Nat.add_assoc]
    ring

theorem right_later (i : ℕ) : ∃ m, 1/2 < r (i+m) := by
  by_contra! hl
  obtain ⟨m,hm⟩ := exists_nat_gt (q r i)
  have hp : 0 < q r (i+m) := one_div_pos.mpr (h.exactPhase _).1
  linarith only [hm, hp, h.run i m (fun k _ => hl k)]

def last (i : ℕ) := Nat.find (h.right_later i)
def next (i : ℕ) := i + h.last i + 1

theorem is_right (i : ℕ) : 1/2 < r (i+h.last i) := Nat.find_spec (h.right_later i)

theorem is_left (i : ℕ) {j : ℕ} (hj : j < h.last i) : r (i+j) ≤ 1/2 :=
  le_of_not_gt (Nat.find_min (h.right_later i) hj)

theorem exit (i : ℕ) : q r (i+h.last i) = 1 + phase r (h.next i) := by
  rw [h.reciprocal, if_neg (h.is_right i).not_ge]
  rfl

theorem strip (i : ℕ) : q r i = ↑(h.last i + 1) + phase r (h.next i) := by
  rw [h.run i (h.last i) (fun _ => h.is_left i), h.exit i, Nat.cast_succ]
  ring

theorem floor (i : ℕ) : ⌊q r i⌋₊ = h.last i + 1 := by
  have hp : 0 < q r i := one_div_pos.mpr (h.exactPhase i).1
  rw [Nat.floor_eq_iff hp.le, h.strip i]
  constructor <;> linarith [(h.exactPhase (h.next i)).1, (h.exactPhase (h.next i)).2]

theorem gauss (i : ℕ) : gaussMap (phase r i) = phase r (h.next i) := by
  change Int.fract (q r i) = _
  rw [h.strip, Int.fract_natCast_add, Int.fract_eq_self.mpr
    ⟨(h.exactPhase _).1.le, (h.exactPhase _).2⟩]

def enter (i a : ℕ) := h.next^[a] i
def digits (i a : ℕ) : ℕ+ := ⟨h.last (h.enter i a) + 1, Nat.succ_pos _⟩

theorem enter_succ (i a : ℕ) : h.enter i (a+1) = h.next (h.enter i a) :=
  Function.iterate_succ_apply' ..

theorem enter_strict (i : ℕ) : StrictMono (h.enter i) := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [h.enter_succ, next]
  omega

theorem code (i : ℕ) : phase r i = gaussCode (h.digits i) := by
  let y := fun a => phase r (h.enter i a)
  have hy (a : ℕ) : y a ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (h.exactPhase _)
  have he (a : ℕ) : y a = gaussInv (h.digits i a) (y (a+1)) := by
    change phase r (h.enter i a) = 1 / (↑(h.last (h.enter i a)+1) + phase r (h.enter i (a+1)))
    rw [h.enter_succ, ← h.strip, q, one_div, one_div, inv_inv]
  have hz (m : ℕ) : inverseError (fun k => (h.digits i k : ℕ)) y m = 0 := by
    simp only [inverseError, ← he,sub_self,abs_zero]
  have hl := gaussCode_error_bound (h.digits i) hy 0
  simp only [hz, add_zero, mul_zero, tsum_zero, shiftDigits_zero, abs_nonpos_iff,
    sub_eq_zero] at hl
  exact hl

theorem irrational (i : ℕ) : Irrational (phase r i) := by
  rw [h.code]
  exact gaussCode_irrational _

theorem gauss_at (i a : ℕ) :
    phase r (h.enter i a) = gaussMap^[a] (phase r i) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [h.enter_succ, ← h.gauss, ih, Function.iterate_succ_apply']

theorem era (i a : ℕ) :
    h.enter i (a+1) - h.enter i a = ⌊1/gaussMap^[a] (phase r i)⌋₊ ∧
    q r (h.enter i a + h.last (h.enter i a)) = 1 + gaussMap^[a+1] (phase r i) := by
  rw [← h.gauss_at, ← h.gauss_at]
  change _ = ⌊q r (h.enter i a)⌋₊ ∧ _
  rw [h.enter_succ, h.floor, h.exit]
  exact ⟨by unfold next; omega, rfl⟩

end Regular

end
end Tidal.Shadow
