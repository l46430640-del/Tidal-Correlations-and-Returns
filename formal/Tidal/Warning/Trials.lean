import Tidal.Warning.Zone

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
open Subsequence (letter)

def choice (j : Fin 3) (n : ℕ) := decide (n = 0 ∧ j = 0 ∨ n = 1 ∧ j = 2)

def Prefix (x : ℝ) (p : ℕ) (j : Fin 3) :=
  letter x p = choice j 0 ∧ letter x (p+1) = choice j 1

variable {x y d : ℝ} {s a w p : ℕ} {f : ℝ → ℝ} {E : Set ℝ} {v : ℕ → Bool} {b : Bool}

private theorem available (ha : Rival.Reaches (f '' E) x) (hf : ∀ l ∈ E, Base (f l))
    (j : Fin 3) : ∀ᶠ i in atTop, ∃ l ∈ E, Agree (i+1) x (f l) ∧ Prefix (f l) (i+1) j := by
  let u (t : ℕ) : ℕ+ := if choice j t then 3 else 1
  obtain ⟨r,hr,c,hc,hw⟩ := word_room u 2
  filter_upwards [ha (c-r) (c+r) (by linarith [hr.1,hc.1])
    (by linarith [hr.1,hc.2]) (by linarith [hr.1])] with i hi
  obtain ⟨_,⟨l,hl,rfl⟩,he,hg⟩ := hi
  have hd := hw _ (i+1) (hf l hl).typical.1 (abs_le.mpr
    ⟨by linarith [hg.1,hr.1],by linarith [hg.2,hr.1]⟩)
  have hh (t) (ht : t < 2) : letter (f l) (i+1+t) = choice j t := by
    change Letter.bits _ _ = _
    cases hu : choice j t
    · rw [Echo.rule (hf l hl),hd _ ht]
      simp [u,hu,Echo.letter]
    exact Pattern.digit_true (hf l hl) (by rw [hd _ ht]; simp [u,hu])
  exact ⟨l,hl,he,hh 0 (by decide),hh 1 (by decide)⟩

theorem choices (ha : Rival.Reaches (f '' E) x) (hf : ∀ l ∈ E, Base (f l)) :
    ∀ᶠ i in atTop, ∃ l : Fin 3 → ℝ, ∀ j, l j ∈ E ∧
      Agree (i+1) x (f (l j)) ∧ Prefix (f (l j)) (i+1) j := by
  filter_upwards [eventually_all.mpr fun j => available ha hf j] with i hi
  exact Classical.skolem.mp hi

/-- The two first answers disagree in all cases. When the next bit
is zero, the third answer differs from both. -/
def Separated (extra : Bool) (g : Fin 3 → ℕ) :=
  g 0 ≠ g 1 ∧ (extra = true → g 0 ≠ g 2 ∧ g 1 ≠ g 2)

def Date (p g : ℕ) (b c : Bool) (j : Fin 3) :=
  p ≤ g ∧ (g = p ↔ choice j 0 ≠ b) ∧
    (choice j 0 = b → (g = p+1 ↔ choice j 1 ≠ c))

theorem separate {g : Fin 3 → ℕ} {r t : Bool} (h : ∀ j, Date p (g j) r t j)
    (he : b = true → r = false) : Separated b g := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  cases r <;> cases t <;> cases b <;>
    simp [Date,Separated,choice] at he h₀ h₁ h₂ ⊢ <;> omega

theorem dates {j : Fin 3} (hx : Base x) (hy : Base y) (ha : Agree (a+w) x y)
    (hb : Block (stencil w v) x a (a+w+(s+1)))
    (h₀ : gaussMap^[a+w] x ≤ d) (hs : gaussMap^[a+w] y ∈ zone v s b)
    (h₁ : 2*d < gaussMap^[a+w] y) (hd : Prefix x (a+w+(s+1)) j)
    (ht : First (differs x y) (gap x y)) :
    Echo.splitAt x y = a+w ∧
    Date (a+w+(s+1)) (gap x y) (letter (gaussMap^[a+w] y) (s+1))
      (letter (gaussMap^[a+w] y) (s+2)) j := by
  have h₂ := zone_digit hs
  have h₃ := hb.tall (by omega)
  have hh := past hx hy ha (by omega) h₂
  have he : ∀ i < a+w+(s+1), ¬ differs x y i := by
    intro i hi
    apply not_not.mpr
    by_cases h : i ≤ a+w
    · exact hh.2 i h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a+w+1 ≤ i by omega)
    refine (hb.letter hx hi).trans (Eq.symm ?_)
    change letter y _ = _
    rw [Subsequence.letter_tail,Function.iterate_succ_apply']
    exact hs.2.1 i (by omega)
  have he' : digit x (a+w) ≠ digit y (a+w) := by
    intro h
    have hk : (3:ℝ) ≤ digit y (a+w) := by exact_mod_cast h₂
    have hu : 2*gaussMap^[a+w] x < gaussMap^[a+w] y := by linarith
    -- Both phases in a single digit interval differ by a factor below two.
    have hxx := (bound hx.typical.1 (a+w)).2
    rw [h] at hxx
    linarith only [hxx,(bound hy.typical.1 (a+w)).1,
      mul_le_mul_of_nonneg_right hk (hx.typical.1.iter (a+w)).1.1.le,
      mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α := ℝ) (digit y (a+w)))]
  rw [← Subsequence.letter_tail,← Subsequence.letter_tail]
  have hv : differs x y (a+w+(s+1)) ↔ choice j 0 ≠ letter y (a+w+(s+1)) := by
    rw [← hd.1]
    rfl
  refine ⟨Scale.split_eq hx.typical.1 hy.typical.1 ha he',
    le_of_not_gt (fun hu => he _ hu ht.1),⟨fun h => hv.mp (h ▸ ht.1),
      fun h => first_eq (P := differs x y) ⟨hv.mpr h,he⟩⟩,fun ho => ?_⟩
  have hr : differs x y (a+w+(s+1)+1) ↔ choice j 1 ≠ letter y (a+w+(s+2)) := by
    rw [← hd.2,show a+w+(s+2) = a+w+(s+1)+1 by omega]
    rfl
  refine ⟨fun h => hr.mp (h ▸ ht.1),fun h => first_eq (P := differs x y) ⟨hr.mpr h,?_⟩⟩
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · exact he i hi
  exact fun h => hv.mp h ho

end
end Tidal.Warning
