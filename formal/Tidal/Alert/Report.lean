import Tidal.Alert.Terminal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Echo (splitAt)

variable {x y p q r s M : ℝ} {a g n i j : ℕ}
  {α : Type} {f : Bool × ℕ → α} {z : ℕ × ℕ}

def confirmed (M r s : ℝ) :=
  ∃ i j, resolved r s (4*exp (-M)) i ∧ Found Prod.snd r s (4*exp (-M)) j

/-- Offsets are bounded even at coincident or rational readings. -/
theorem bounded : confirmed M r s ↔
    ∃ i ≤ 2*⌈M⌉₊, ∃ j < 2*⌈M⌉₊,
      resolved r s (4*exp (-M)) i ∧ Found Prod.snd r s (4*exp (-M)) j :=
  ⟨fun ⟨i,j,hg,hn⟩ => ⟨i,hg.1.finite,j,hn.finite,hg,hn⟩,
    fun ⟨i,_,j,_,hg,hn⟩ => ⟨i,j,hg,hn⟩⟩

theorem accepts.confirmed (h : accepts M r s) : confirmed M r s := by
  obtain ⟨i,j,hi,hj⟩ := h
  exact ⟨i,j,hi.resolved,hj⟩

def report (a : ℕ) (M r s : ℝ) : Option (ℕ × ℕ) :=
  if confirmed M r s then some (a+gap r s,a+splitAt r s) else none

theorem report_eq (hg : resolved r s (4*exp (-M)) i)
    (hn : Found Prod.snd r s (4*exp (-M)) j) :
    report a M r s = some (a+i,a+j) := by
  have hi : gap r s = i := first_eq (P := differs r s) hg.2.2
  have hj : splitAt r s = j := first_eq (P := fun t => digit r t ≠ digit s t) hn.2.2
  rw [report,if_pos (show confirmed M r s from ⟨_,_,hg,hn⟩),hi,hj]

/-- The output has only one interpretation throughout both intervals.
This is a deterministic certificate, not a statement about typical inputs. -/
theorem certified (h : report a M r s = some z)
    (hp : |p-r| ≤ 4*exp (-M)) (hq : |q-s| ≤ 4*exp (-M)) :
    ∃ i j, z = (a+i,a+j) ∧ split Prod.fst p q i ∧ split Prod.snd p q j := by
  have he : confirmed M r s := by_contra fun hv => by rw [report,if_neg hv] at h; cases h
  obtain ⟨i,j,hg,hn⟩ := he
  exact ⟨i,j,Option.some.inj (h.symm.trans (report_eq hg hn)),hg.stable hp hq,hn.stable hp hq⟩

theorem offset (x : ℝ) (a i : ℕ) : row (gaussMap^[a] x) i = row x (a+i) := by
  rw [row,row,Letter.bits,Letter.bits,digit,digit,add_comm a,Function.iterate_add_apply]

theorem split.shift (h : split f x y g) (ha : a ≤ g) :
    split f (gaussMap^[a] x) (gaussMap^[a] y) (g-a) := by
  unfold split First
  simp only [offset,Nat.add_sub_of_le ha]
  exact ⟨h.1,fun i hi => h.2 _ (show a+i < g by omega)⟩

theorem split.lift (h : split f (gaussMap^[a] x) (gaussMap^[a] y) i)
    (hp : ∀ t < a, f (row x t) = f (row y t)) : split f x y (a+i) := by
  simp only [split,First,offset] at h
  refine ⟨h.1,fun j hj => ?_⟩
  rcases lt_or_ge j a with h₁|h₁
  · exact not_not.mpr (hp j h₁)
  have hi := h.2 (j-a) (by omega)
  rwa [Nat.add_sub_of_le h₁] at hi

theorem true_dates (h : report a M r s = some z)
    (hp : |r-gaussMap^[a] x| ≤ 4*exp (-M)) (hq : |s-gaussMap^[a] y| ≤ 4*exp (-M))
    (he : ∀ t < a, row x t = row y t) :
    split Prod.fst x y z.1 ∧ split Prod.snd x y z.2 := by
  rw [abs_sub_comm] at hp hq
  obtain ⟨i,j,rfl,hg,hn⟩ := certified h hp hq
  exact ⟨hg.lift fun _ ht => congrArg Prod.fst (he _ ht),
    hn.lift fun _ ht => congrArg Prod.snd (he _ ht)⟩

theorem matching (hg : split Prod.fst x y (gap x y)) (hn : split Prod.snd x y (splitAt x y))
    (ha : a ≤ min (gap x y) (splitAt x y)) : ∀ t < a, row x t = row y t :=
  fun _ ht => Prod.ext (not_not.mp (hg.2 _ (ht.trans_le (le_min_iff.mp ha).1)))
    (not_not.mp (hn.2 _ (ht.trans_le (le_min_iff.mp ha).2)))

theorem exact_report (h : report a M r s = some z)
    (hp : |r-gaussMap^[a] x| ≤ 4*exp (-M)) (hq : |s-gaussMap^[a] y| ≤ 4*exp (-M))
    (he : ∀ t < a, row x t = row y t) :
    z = (gap x y,splitAt x y) := by
  obtain ⟨hg,hn⟩ := true_dates h hp hq he
  exact Prod.ext (first_eq (P := differs x y) hg).symm
    (first_eq (P := fun t => digit x t ≠ digit y t) hn).symm

theorem answer (hc : confirmed M r s)
    (hp : |r-gaussMap^[a] x| ≤ 4*exp (-M)) (hq : |s-gaussMap^[a] y| ≤ 4*exp (-M))
    (he : ∀ t < a, row x t = row y t) :
    report a M r s = some (gap x y,splitAt x y) := by
  obtain ⟨i,j,hg,hn⟩ := hc
  have hv := report_eq (a := a) hg hn
  exact hv.trans (congrArg some (exact_report hv hp hq he))

end
end Tidal.Alert
