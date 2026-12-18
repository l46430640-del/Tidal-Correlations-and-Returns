import Tidal.Deviation.Median

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! A deletion is allowed on either record, keeping the relative
order and requiring all remaining letters to match. -/

def letter (x : ℝ) (i : ℕ) := bit (gaussMap^[i] x)

def Fits (n m : ℕ) (f : ℕ → ℕ) :=
  StrictMono f ∧ ∀ i < m, f i < n

def Matches (p : Pair) (n m : ℕ) :=
  ∃ f g : ℕ → ℕ, Fits n m f ∧ Fits n m g ∧ ∀ i < m, letter p.1 (f i) = letter p.2 (g i)

def longest (n : ℕ) (p : Pair) := Nat.findGreatest (Matches p n) n

def erased (n : ℕ) (p : Pair) := n - longest n p

def cost (n : ℕ) (p : Pair) : ℝ := erased n p

def share (n : ℕ) (p : Pair) := cost n p/n

variable {x y : ℝ} {n m k i : ℕ} {p q : Pair} {f g : ℕ → ℕ}

theorem Fits.size (h : Fits n m f) : m ≤ n :=
  le_of_not_gt (fun hn => (h.2 n hn).not_ge (h.1.id_le n))

theorem Fits.identity (n : ℕ) : Fits n n id := ⟨strictMono_id,fun _ h => h⟩

theorem Fits.empty (n : ℕ) : Fits n 0 id := ⟨strictMono_id,by simp⟩

theorem Matches.le (h : Matches p n m) : m ≤ longest n p :=
  Nat.le_findGreatest (P := Matches p n) h.choose_spec.choose_spec.1.size h

theorem optimal (n : ℕ) (p : Pair) : Matches p n (longest n p) :=
  Nat.findGreatest_spec (P := Matches p n) (Nat.zero_le n)
    ⟨_,_,Fits.empty n,Fits.empty n,by simp⟩

theorem longest_le (n : ℕ) (p : Pair) : longest n p ≤ n := Nat.findGreatest_le _

theorem cost_eq (n : ℕ) (p : Pair) : cost n p = (n:ℝ)-longest n p :=
  Nat.cast_sub (longest_le ..)

theorem cost_range (n : ℕ) (p : Pair) : cost n p ∈ Icc 0 (n:ℝ) :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.sub_le ..)⟩

theorem share_range (n : ℕ) (p : Pair) : share n p ∈ Icc 0 (1:ℝ) :=
  ⟨div_nonneg (cost_range n p).1 (Nat.cast_nonneg _),
    div_le_one_of_le₀ (cost_range n p).2 (Nat.cast_nonneg _)⟩

def join (n m : ℕ) (f g : ℕ → ℕ) (i : ℕ) :=
  if i < m then f i else n + g (i-m)

theorem Fits.joined {n' m' : ℕ} (hf : Fits n m f) (hg : Fits n' m' g) :
    Fits (n+n') (m+m') (join n m f g) := by
  constructor
  · intro i j hij
    unfold join
    split_ifs with hi hj
    · exact hf.1 hij
    · exact (hf.2 i hi).trans_le (Nat.le_add_right ..)
    · omega
    exact Nat.add_lt_add_left (hg.1 (by omega)) _
  intro i hi
  unfold join
  split
  next h => exact (hf.2 i h).trans_le (Nat.le_add_right ..)
  exact Nat.add_lt_add_left (hg.2 _ (by omega)) _

theorem letter_tail (x : ℝ) (n i : ℕ) :
    letter x (n+i) = letter (gaussMap^[n] x) i := by
  rw [letter,letter,add_comm,Function.iterate_add_apply]

theorem concatenate {m' : ℕ} (h : Matches p n m)
    (hu : Matches (moves n n p) k m') :
    Matches p (n+k) (m+m') := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  obtain ⟨f',g',hf',hg',he'⟩ := hu
  refine ⟨_,_,hf.joined hf',hg.joined hg',?_⟩
  intro i hi
  by_cases hm : i < m
  · rw [join,join,if_pos hm,if_pos hm]
    exact he i hm
  rw [join,join,if_neg hm,if_neg hm,letter_tail,letter_tail]
  exact he' (i-m) (by omega)

theorem appending (p : Pair) (n k : ℕ) :
    cost (n+k) p ≤ cost n p+cost k (moves n n p) := by
  rw [cost_eq,cost_eq,cost_eq,Nat.cast_add]
  have h := Nat.cast_le (α := ℝ) |>.mpr (concatenate (optimal n p) (optimal k (moves n n p))).le
  rw [Nat.cast_add] at h
  linarith

theorem Fits.dropped (hf : Fits (n+k) m f) :
    Fits k (m-n) (fun i => f (n+i)-n) := by
  constructor
  · intro i j hij
    have he : n+i ≤ f (n+i) := hf.1.id_le _
    have hg := hf.1 (Nat.add_lt_add_left hij n)
    dsimp
    omega
  intro i hi
  have h := hf.2 (n+i) (by omega)
  have he : n+i ≤ f (n+i) := hf.1.id_le _
  dsimp
  omega

theorem Matches.drop (h : Matches p (n+k) m) : Matches (moves n n p) k (m-n) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  refine ⟨_,_,hf.dropped,hg.dropped,?_⟩
  intro i hi
  have hl : n+i ≤ f (n+i) := hf.1.id_le _
  have hr : n+i ≤ g (n+i) := hg.1.id_le _
  change letter (gaussMap^[n] p.1) (f (n+i)-n) = letter (gaussMap^[n] p.2) (g (n+i)-n)
  rw [← letter_tail, ← letter_tail,
    Nat.add_sub_of_le ((Nat.le_add_right n i).trans hl),
    Nat.add_sub_of_le ((Nat.le_add_right n i).trans hr)]
  exact he (n+i) (by omega)

theorem cancellation (h : ∀ i < n, letter x i = letter y i) (k : ℕ) :
    cost (n+k) (x,y) = cost k (moves n n (x,y)) := by
  have hz : Matches (x,y) n n := ⟨id,id,.identity _,.identity _,h⟩
  have hl := (concatenate hz (optimal k _)).le
  have hu := (optimal (n+k) (x,y)).drop.le
  unfold cost erased
  congr 1
  omega

end
end Tidal.Subsequence
