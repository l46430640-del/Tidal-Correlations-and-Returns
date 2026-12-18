import Tidal.Alert.Interval

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)

variable {α : Type} {f : Bool × ℕ → α}
    {x y p q r : ℝ} {a j n : ℕ}

def split (f : Bool × ℕ → α) (x y : ℝ) (n : ℕ) :=
  First (fun i => f (row x i) ≠ f (row y i)) n

/-- A positive answer uses no information about the size of the
perturbation. j is the reported offset, starting at zero. -/
def Found (f : Bool × ℕ → α) (p q r : ℝ) (j : ℕ) :=
  certain p r j ∧ certain q r j ∧ split f p q j

theorem certain.of_bound (hp : |p-x| ≤ r) (h : ∀ z, |z-x| ≤ 2*r → Matches x z j) :
    certain p r j := by
  have hr := (abs_nonneg _).trans hp
  refine (certain_iff hr).mpr ?_
  intro z hz
  have hu := h z (by linarith only [hz,hp,abs_sub_le z p x])
  have hv := h p (by linarith only [hr,hp])
  exact ⟨hu.1,fun i hi => ⟨(hu.2 i hi).1.trans ((hv.2 i hi).1.symm),
    (hu.2 i hi).2.trans ((hv.2 i hi).2.symm)⟩⟩

theorem certain.read (h : certain p r j) (hp : |p-gaussMap^[a] x| ≤ r)
    (i : ℕ) (hi : i ≤ j) : row p i = row x (a+i) := by
  rw [abs_sub_comm] at hp
  have hh := ((certain_iff ((abs_nonneg _).trans hp)).mp h _ hp).2 i hi
  rw [row,row,bits,bits,digit,digit,add_comm a,Function.iterate_add_apply]
  exact Prod.ext hh.1.symm hh.2.symm

theorem transfer (hp : |p-gaussMap^[a] x| ≤ r) (hq : |q-gaussMap^[a] y| ≤ r)
    (h₁ : certain p r j) (h₂ : certain q r j) :
    split f p q j ↔ First (fun i => f (row x (a+i)) ≠ f (row y (a+i))) j := by
  simp only [split,First,h₁.read hp j le_rfl,h₂.read hq j le_rfl]
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => by rw [h₁.read hp i hi.le,h₂.read hq i hi.le]

theorem found_iff (hn : split f x y n) (ha : a ≤ n) (hp : |p-gaussMap^[a] x| ≤ r)
    (hq : |q-gaussMap^[a] y| ≤ r) :
    Found f p q r j ↔ certain p r j ∧ certain q r j ∧ a+j = n := by
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  rw [transfer hp hq h₁ h₂]
  constructor
  · intro he
    exact le_antisymm (le_of_not_gt fun h =>
      he.2 (n-a) (by omega) (by dsimp only; rw [Nat.add_sub_of_le ha]; exact hn.1))
      (le_of_not_gt fun h => hn.2 _ h he.1)
  rintro rfl
  exact ⟨hn.1,fun i hi => hn.2 _ (by omega)⟩

theorem Found.apart (h : Found f p q r j) : 2*r < |p-q| := by
  by_contra! he
  let w := (p+q)/2
  have hp : |p-w| ≤ r := by unfold w; rw [abs_le] at he ⊢; constructor <;> linarith
  have hq : |q-w| ≤ r := by unfold w; rw [abs_le] at he ⊢; constructor <;> linarith
  have h₁ := h.1.read (a := 0) (x := w) hp j le_rfl
  have h₂ := h.2.1.read (a := 0) (x := w) hq j le_rfl
  exact h.2.2.1 (congrArg f (h₁.trans h₂.symm))

end
end Tidal.Alert
