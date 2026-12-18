import Tidal.Assembly.Level

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Spelling (peak peak_pos)

variable {δ d C σ α c : ℝ} {u : Flux.Base} {S : Set ℝ} {N : Assembly δ d C σ u S}
  {v : ℕ → ℕ → ℝ} {R w j : ℕ} {F : Set ℝ}

/-- The strongest available observer is bounded on the outside;
the weakest, required to answer exactly on time, on the inside. -/
def Prices (N : Assembly δ d C σ u S) (R w : ℕ) (α : ℝ) (F : Set ℝ) :=
  N.independent R w α ⊆ F ∧ F ⊆ N.feasible R w α

theorem instruments (h : N.Equivalent) (hR : 1 < R) (ha : 0 ≤ α) (w : ℕ) :
    N.Prices R w α (N.feasible R w α) ∧ N.Prices R w α (N.independent R w α) ∧
    N.Prices R w α (N.blind R w α) ∧
    (∀ info : ℝ → ℝ, N.Prices R w α (N.archived R w info α)) ∧
    ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
      N.Prices R w α (N.atPair R w r t α) := by
  obtain ⟨hf,hs⟩ := h R hR w α ha
  have hp : N.Prices R w α (N.feasible R w α) := ⟨independent_subset hR,Subset.rfl⟩
  have hu (info : ℝ → ℝ) : N.Prices R w α (N.archived R w info α) :=
    ⟨to_blind.trans to_archive,disclose.trans (le_of_eq hf.symm)⟩
  exact ⟨hp,⟨Subset.rfl,independent_subset hR⟩,
    ⟨to_blind,to_archive.trans (hu id).2⟩,hu,fun r t => by rw [← hs r t]; exact hp⟩

theorem Steps.levels (h : N.Steps) (hR : 1 < R) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hf : N.Prices R w α F) :
    Ioi (2*((w:ℝ)+level 0.92 α)) ⊆ F ∧ F ⊆ Ioi (2*((w:ℝ)+level (1/2) α)) := by
  have hp := level_pos ha.1 ha.2
  constructor
  · have hj := hp.trans_le (adjacent ha.1).1
    have hs := level_enough ha
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hk] at hs ⊢
    rw [Nat.cast_succ,← add_assoc]
    rw [← (h k _ ⟨le_rfl,discount k⟩ w R hR).2.1]
    intro c hc
    obtain ⟨b,P,hP⟩ := hc
    refine hf.1 ⟨b,P,?_⟩
    filter_upwards [hP] with l hl
    obtain ⟨hl,ht⟩ := hl
    exact ⟨hl,fun β hβ => ht _ (hs.trans_lt hβ)⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hk,Nat.cast_succ,← add_assoc]
  have hu := max_lt (level_required ha hk) (discount k)
  rw [← (h k _ ⟨le_max_right ..,hu⟩ w R hR).1]
  intro c hc
  obtain ⟨b,P,hP⟩ := hf.2 hc
  refine ⟨b,P,?_⟩
  filter_upwards [hP] with l hl
  obtain ⟨hl,ht⟩ := hl
  exact ⟨hl,fun β hβ => ht _ ((le_max_left ..).trans_lt hβ)⟩

theorem Steps.cost_range (h : N.Steps) (hR : 1 < R)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hf : N.Prices R w α F) :
    sInf F-2*w ∈ Icc (2*(level (1/2) α:ℝ)) (2*(level 0.92 α:ℝ)) ∧
      sInf F-2*w-2*log (1/α)/Spelling.rate ∈ Icc (-1.5:ℝ) 1.83 := by
  obtain ⟨hi,ho⟩ := h.levels hR ha hf
  have hl := csInf_le_csInf bddBelow_Ioi (nonempty_Ioi.mono hi) ho
  have hu := csInf_le_csInf (bddBelow_Ioi.mono ho) nonempty_Ioi hi
  rw [csInf_Ioi] at hl hu
  obtain ⟨hl',hu'⟩ := level_remainder ha
  rw [mul_div_assoc]
  constructor <;> constructor <;> linarith only [hl,hu,hl',hu']

theorem Steps.price_eq (h : N.Steps) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hl : level (1/2) α = level 0.92 α) (w : ℕ) :
    N.ExactPrice w α (2*((w:ℝ)+level 0.92 α)) := by
  have hp := level_pos ha.1 ha.2
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hs := level_enough ha
  rw [← hl,hk] at hs ⊢
  rw [Nat.cast_succ,← add_assoc]
  exact h k _ ⟨hs,level_required ha hk⟩ w

end
end Tidal.Letter.Assembly
