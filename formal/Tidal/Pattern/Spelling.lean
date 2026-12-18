import Tidal.Pattern.Freedom

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

variable {D H : Set ℝ} {δ : ℝ}
  {u : ℕ → Bool} {r : ℕ → ℕ} {V : ℝ → ℕ → Bool} {T : ℝ → ℕ → ℕ}
  {b k n : ℕ}

def encode (v : Fin k → Bool) (j : Fin k) : Fin 3 := if v j then 2 else 0

theorem encode_eq (v : Fin k → Bool) (j : Fin k) (z : Bool) :
    Echo.letter ((encode v j).val+1) z = v j := by
  cases h : v j <;> simp [encode,h,Echo.letter]

structure Spelling (u v : ℕ → Bool) (r s : ℕ → ℕ) (n : ℕ) (w : Fin k → Bool) : Prop where
  before : ∀ i < n, u i = v i
  first : First (fun i => r i ≠ s i) n
  block : ∀ j : Fin k, v (n+j) = w j

theorem weaken {P Q : ℕ → Prop} {a : ℝ} (h : Letter.Span.frequencyAtLeast P a)
    (hf : ∀ i, P i → Q i) : Letter.Span.frequencyAtLeast Q a := by
  intro d hd
  filter_upwards [h d hd] with N hN
  refine hN.trans_le (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity))
  intro i _
  split_ifs <;> grind

theorem Freedom.write (h : Freedom D u r V T) (hd : RightFull H) (hδ : 0 < δ) (b : ℕ)
    (hk : 0 < k) :
    Letter.Span.frequencyAtLeast
      (fun i => ∃ n ∈ Icc (i+1) (i+2), (∀ j < b, u (n+j) = true) ∧
        ∀ w : Fin k → Bool, ∃ ε ∈ D ∩ H, ε ∈ Ioo 0 δ ∧ Spelling u (V ε) r (T ε) n w)
      (chance 3 (b+3)) := by
  apply weaken (h.many H hd δ hδ 3 le_rfl b k hk)
  rintro i ⟨n,hn,_,hu,hv⟩
  refine ⟨n,hn,fun j hj => ?_,fun w => ?_⟩
  · rw [h.here,hu _ hj]; rfl
  obtain ⟨ε,hε,he,hv'⟩ := hv (encode w)
  refine ⟨ε,hε,he,hv'.before,hv'.first,fun j => ?_⟩
  rw [h.there ε hε.1,hv'.block j,encode_eq]

/-- One scale interval suffices for the whole finite list of words. -/
def Band (D : Set ℝ) (u : ℕ → Bool) (r : ℕ → ℕ) (V : ℝ → ℕ → Bool)
    (T : ℝ → ℕ → ℕ) (k : ℕ) (p q : ℝ) :=
  ∃ n ≥ k, (∀ j < k, u (n+j) = true) ∧ ∀ w : Fin k → Bool,
    ∃ ε ∈ D, ε ∈ Ioo p q ∧ Spelling u (V ε) r (T ε) n w

theorem Freedom.band (h : Freedom D u r V T) (hd : RightFull H) (hδ : 0 < δ)
    (hk : 0 < k) : ∃ η > 0, η < δ ∧ Band (D ∩ H) u r V T k η δ := by
  obtain ⟨i,hi,n,hn,hu,hv⟩ := frequently_atTop.mp
    ((h.write hd hδ k hk).often (chance_pos ..)) k
  choose e he hm hs using hv
  obtain ⟨v,_,hm'⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have hp := half_pos (hm v).1
  have hh := half_lt_self (hm v).1
  exact ⟨_,hp,hh.trans (hm v).2,n,hi.trans ((Nat.le_succ i).trans hn.1),hu,fun w =>
    ⟨e w,he w,⟨hh.trans_le (hm' _ (Finset.mem_univ _)),(hm w).2⟩,hs w⟩⟩

end
end Tidal.Pattern
