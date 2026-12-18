import Tidal.Crossover.Joint

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! After dropping the first a matched pairs, both remaining lists
lie in their length N-a tails and still have exactly the same
deletion count as before. -/

variable {N a i : ℕ} {s : Finset ℕ}

def suffixIndex (N a : ℕ) (s : Finset ℕ) (i : ℕ) :=
  indices N s (a+i)-a

def suffixSet (N a : ℕ) (s : Finset ℕ) :=
  (Finset.range (s.card-a)).image (suffixIndex N a s)

theorem inside {i : ℕ} (hs : s ⊆ Finset.range N) (hi : i < s.card) :
    indices N s i < N := by
  rw [indices,dif_pos hi]
  exact Finset.mem_range.mp (hs (s.orderEmbOfFin_mem rfl _))

theorem suffix_mono (hs : s ⊆ Finset.range N) (a : ℕ) :
    StrictMono (suffixIndex N a s) := by
  intro i j hij
  have ht := inc hs (Nat.add_lt_add_left hij a)
  have hl : a+i ≤ indices N s (a+i) := (inc hs).id_le _
  unfold suffixIndex
  omega

theorem suffix_card (hs : s ⊆ Finset.range N) (a : ℕ) : (suffixSet N a s).card = s.card-a := by
  rw [suffixSet,Finset.card_image_of_injective _ (suffix_mono hs a).injective,Finset.card_range]

theorem suffix_sub (hs : s ⊆ Finset.range N) (a : ℕ) :
    suffixSet N a s ⊆ Finset.range (N-a) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hh := Finset.mem_range.mp hi
  have hl := inside hs (i := a+i) (by omega)
  have hu : a+i ≤ indices N s (a+i) := (inc hs).id_le _
  apply Finset.mem_range.mpr
  unfold suffixIndex
  omega

theorem suffix_index (hs : s ⊆ Finset.range N) (ha : a ≤ s.card) (i : ℕ) :
    a+indices (N-a) (suffixSet N a s) i = indices N s (a+i) := by
  have hl : a+i ≤ indices N s (a+i) := (inc hs).id_le _
  rw [indices]
  split
  next hi =>
    have he : (fun j : Fin (suffixSet N a s).card => suffixIndex N a s j) =
        (suffixSet N a s).orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique _ (fun j => Finset.mem_image.mpr ⟨j.val,
        Finset.mem_range.mpr ((suffix_card hs a) ▸ j.isLt),rfl⟩)
        (fun _ _ hij => suffix_mono hs a hij)
    rw [← he]
    change a + (indices N s (a+i)-a) = _
    omega
  next hi =>
    have hb : s.card ≤ N := (Finset.card_le_card hs).trans_eq (Finset.card_range _)
    rw [suffix_card hs a] at hi ⊢
    rw [indices,dif_neg (by omega)]
    omega

def suffix (u : Trial) (a : ℕ) : Trial :=
  ⟨u.N-a,shifted u.p.1 u.p.2 a,suffixSet u.N a u.s,suffixSet u.N a u.t,
    suffix_sub u.left a,suffix_sub u.right a,
    by rw [suffix_card u.left,suffix_card u.right,u.equi]⟩

theorem suffix_starts (u : Trial) (a r : ℕ) :
    (suffix u a).starts r = u.starts r-a := by
  simp only [Trial.starts,suffix,suffix_card u.left]
  omega

theorem suffix_holes (u : Trial) (ha : a ≤ u.s.card) : (suffix u a).holes = u.holes := by
  have hn := ha.trans ((Finset.card_le_card u.left).trans_eq (Finset.card_range _))
  simp only [Trial.holes,suffix,suffix_card u.left,Nat.cast_sub ha,Nat.cast_sub hn]
  ring

theorem suffix_labels {ι : Type*} {W : (ℕ → Pair) → ι} (u : Trial)
    (ha : a ≤ u.s.card) (i : ℕ) :
    labels (suffix u a) W i = labels u W (a+i) := by
  have hb := ha.trans_eq u.equi
  simp only [suffix,labels,listed,shifted,moves_add,add_comm _ a,add_assoc,
    suffix_index u.left ha,suffix_index u.right hb]

end
end Tidal.Crossover
