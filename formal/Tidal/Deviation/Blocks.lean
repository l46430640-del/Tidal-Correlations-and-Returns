import Tidal.Deviation.Tail

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! The sampling times in the two coordinates may be different. A
conditional bound for any list of disjoint blocks is enough to control
every choice of the exceptional sublist. -/

def Spaced (L : ℕ) (f : ℕ → ℕ) := ∀ i j, i < j → f i+L ≤ f j

def allHits (B : Set Pair) (f g : ℕ → ℕ) (S : Finset ℕ) :=
  {p | ∀ i ∈ S, moves (f i) (g i) p ∈ B}

variable {L n : ℕ} {c : ℝ} {B : Set Pair} {f g : ℕ → ℕ}

theorem knownHits (h : Known L L B) (hf : Spaced L f) (hg : Spaced L g)
    {S : Finset ℕ} (hn : ∀ i ∈ S, i < n) :
    Known (f n) (g n) (allHits B f g S) := by
  constructor
  · simp only [allHits,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_moves _ _ h.meas
  intro p hp hv q hq hh i hi
  exact h.fixed _ (hp _ hi) (hv.moves ..) _ (hq.moves ..)
    (hh.shift (hf _ _ (hn i hi)) (hg _ _ (hn i hi)))

theorem hits_le (h : Known L L B) (hf : Spaced L f) (hg : Spaced L g)
    (hb : 4*area B ≤ ENNReal.ofReal (exp (-c))) (S : Finset ℕ) :
    area (allHits B f g S) ≤ ENNReal.ofReal (exp (-c*S.card)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [allHits]
  | insert n S hn ih =>
    have he : allHits B f g (insert n S) = allHits B f g S ∩ (moves (f n) (g n) ⁻¹' B) := by
      ext p
      simp [allHits,and_comm]
    have hl := (knownHits h hf hg hn).conditional h.meas
    rw [he,Finset.card_insert_of_notMem (fun hi => (hn n hi).false),Nat.cast_add,Nat.cast_one,
      show -c*((S.card:ℝ)+1) = -c+-c*S.card by ring,exp_add,
      ENNReal.ofReal_mul (exp_pos _).le]
    exact hl.trans (mul_le_mul' hb ih)

def badStarts (B : Set Pair) (f g : ℕ → ℕ) (p : Pair) (n : ℕ) :=
  (Finset.range n).filter fun i => moves (f i) (g i) p ∈ B

def many (B : Set Pair) (f g : ℕ → ℕ) (δ : ℝ) (n : ℕ) :=
  {p | δ*n ≤ ((badStarts B f g p n).card:ℝ)}

variable {δ : ℝ}

theorem many_le (h : Known L L B) (hf : Spaced L f) (hg : Spaced L g)
    (hd : 0 < δ) (hb : 4*area B ≤ ENNReal.ofReal (exp (-(2/δ)))) (n : ℕ) :
    area (many B f g δ n) ≤ ENNReal.ofReal (exp (-(n:ℝ))) := by
  let P := (Finset.range n).powerset
  let Z (S : Finset ℕ) := if δ*n ≤ (S.card:ℝ) then allHits B f g S else ∅
  have hh : many B f g δ n ⊆ ⋃ S ∈ P, Z S := by
    intro p hp
    let S := badStarts B f g p n
    have hs : S ⊆ Finset.range n := Finset.filter_subset ..
    refine mem_iUnion.mpr ⟨S,mem_iUnion.mpr ⟨Finset.mem_powerset.mpr hs,?_⟩⟩
    unfold Z
    rw [if_pos (show δ*n ≤ (S.card:ℝ) from hp)]
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  have hz (S : Finset ℕ) : area (Z S) ≤ ENNReal.ofReal (exp (-2*n)) := by
    unfold Z
    split
    next hs =>
      refine (hits_le h hf hg hb S).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
      field_simp
      linarith
    simp
  apply (measure_mono hh).trans
  apply (measure_biUnion_finset_le P Z).trans
  apply (Finset.sum_le_sum (fun i _ => hz i)).trans
  unfold P
  rw [Finset.sum_const,Finset.card_powerset,Finset.card_range,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  nth_rw 1 [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left log_bounds.2 (Nat.cast_nonneg n)]

end
end Tidal.Deviation
