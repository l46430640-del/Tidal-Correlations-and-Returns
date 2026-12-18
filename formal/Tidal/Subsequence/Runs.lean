import Tidal.Subsequence.Path

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory
open Deviation (Pair bit)
open scoped ENNReal Classical

/-! Index each run by its ordinal, with parity determined by its bit.
The offset k counts backwards from the last letter of a run. -/

def crest : ℕ → ℝ → Prop
  | 0, x => bit x ≠ bit (gaussMap x)
  | k+1, x => bit x = bit (gaussMap x) ∧ crest k (gaussMap x)

def visits (k n : ℕ) (x : ℝ) :=
  (Finset.range n).filter fun i => crest k (gaussMap^[i] x)

def number (x : ℝ) (n : ℕ) := (visits 0 n x).card + (bit x).toNat

variable {i j n m k l : ℕ} {x y : ℝ}

theorem zero_number (x : ℝ) : number x 0 = (bit x).toNat := by simp [number,visits]

theorem next (x : ℝ) (n : ℕ) :
    number x (n+1) = number x n + if crest 0 (gaussMap^[n] x) then 1 else 0 := by
  unfold number visits
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
    omega
  omega

theorem mono (x : ℝ) : Monotone (number x) :=
  monotone_nat_of_le_succ fun n => by rw [next]; omega

theorem parity (x : ℝ) (i : ℕ) : number x i % 2 = (letter x i).toNat := by
  induction i with
  | zero => rw [zero_number,letter,Function.iterate_zero_apply]; cases bit x <;> rfl
  | succ i ih =>
    rw [next,crest,letter,Function.iterate_succ_apply']
    unfold letter at ih
    cases hb : bit (gaussMap^[i] x) <;> cases h : bit (gaussMap (gaussMap^[i] x)) <;>
      simp [hb] at ih ⊢ <;> omega

theorem crest_end (h : crest k (gaussMap^[i] x)) :
    number x (i+k) = number x i ∧ number x (i+k+1) = number x i + 1 := by
  induction k generalizing i with
  | zero => simp [next,h]
  | succ k ih =>
    rw [crest] at h
    have he : number x (i+1) = number x i := by simp [next,crest,h.1]
    have ht := ih (i := i+1) (by rw [Function.iterate_succ_apply']; exact h.2)
    rwa [show i+k.succ = i+1+k by omega,← he]

theorem same_end (hi : crest k (gaussMap^[i] x)) (hj : crest l (gaussMap^[j] x))
    (he : number x i = number x j) : i+k = j+l := by
  obtain ⟨hi₁,hi₂⟩ := crest_end hi
  obtain ⟨hj₁,hj₂⟩ := crest_end hj
  rcases lt_trichotomy (i+k) (j+l) with h|h|h
  · have := mono x (show i+k+1 ≤ j+l by omega)
    omega
  · exact h
  have := mono x (show j+l+1 ≤ i+k by omega)
  omega

def seen (n : ℕ) (x : ℝ) (j k : ℕ) :=
  ∃ i < n, number x i = j ∧ crest k (gaussMap^[i] x)

abbrev Tag := Lex (ℕ × ℕᵒᵈ)
def key : ℕ × ℕ ↪ Tag :=
  ((Equiv.refl ℕ).prodCongr OrderDual.toDual |>.trans toLex).toEmbedding

def reads (z : Tag) (x : ℝ) (i : ℕ) :=
  number x i = (ofLex z).1 ∧ crest (OrderDual.ofDual (ofLex z).2) (gaussMap^[i] x)

theorem ordered {a b : Tag} (h : a < b) (ha : reads a x i) (hb : reads b x j) : i < j := by
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex a) (y := ofLex b)).mp h with ht|⟨he,ht⟩
  · exact lt_of_not_ge fun hji => ht.not_ge (by rw [← ha.1,← hb.1]; exact mono x hji)
  have he' := same_end ha.2 hb.2 (ha.1.trans (he.trans hb.1.symm))
  change OrderDual.ofDual (ofLex b).2 < OrderDual.ofDual (ofLex a).2 at ht
  omega

theorem read_letters {a : Tag} (ha : reads a x i) (hb : reads a y j) : letter x i = letter y j := by
  have he := congrArg (fun v : ℕ => v%2) (ha.1.trans hb.1.symm)
  rw [parity,parity] at he
  cases hx : letter x i <;> cases hy : letter y j <;> simp_all

variable {n m : ℕ} {s : Finset (ℕ × ℕ)} {x : ℝ}

theorem alignment (h : ∀ z ∈ s, seen n x z.1 z.2) :
    ∃ f, Fits n s.card f ∧ ∀ i : Fin s.card,
      reads ((s.map key).orderEmbOfFin (Finset.card_map key) i) x (f i) := by
  let a := (s.map key).orderEmbOfFin (Finset.card_map key)
  have he (i : Fin s.card) : ∃ j < n, reads (a i) x j := by
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp ((s.map key).orderEmbOfFin_mem (Finset.card_map key) i)
    unfold a
    rw [← he]
    exact h v hv
  choose g hg hread using he
  let f (i : ℕ) := if h : i < s.card then g ⟨i,h⟩ else n+(i-s.card)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j hij
    unfold f
    split_ifs with hi hj
    · exact ordered (a.strictMono (show (⟨i,hi⟩ : Fin s.card) < ⟨j,hj⟩ from hij)) (hread _) (hread _)
    · exact (hg _).trans_le (Nat.le_add_right ..)
    all_goals omega
  · intro i hi
    simpa [f,hi] using hg ⟨i,hi⟩
  intro i
  simpa [f] using hread i

theorem realize {p : Pair} (h : ∀ z ∈ s, seen n p.1 z.1 z.2 ∧ seen n p.2 z.1 z.2) :
    s.card ≤ longest n p := by
  obtain ⟨f,hf,hx⟩ := alignment (s := s) fun z hz => (h z hz).1
  obtain ⟨g,hg,h'⟩ := alignment (s := s) fun z hz => (h z hz).2
  apply Matches.le
  exact ⟨_,_,hf,hg,fun i hi => read_letters (hx ⟨i,hi⟩) (h' ⟨i,hi⟩)⟩

theorem common (n m r : ℕ) (p : Pair) :
    (∑ k ∈ Finset.range r, ∑ j ∈ Finset.range m,
      if seen n p.1 j k ∧ seen n p.2 j k then (1:ℝ) else 0) ≤ longest n p := by
  rw [Finset.sum_comm,← Finset.sum_product']
  simp only [Finset.sum_boole]
  apply Nat.cast_le.mpr
  exact realize fun _ hz => (Finset.mem_filter.mp hz).2

end
end Tidal.Subsequence
