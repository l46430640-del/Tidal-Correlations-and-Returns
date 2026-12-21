import Tidal.Balance.Signature

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Letter (Logbook PairData Marks)
open Deviation (record readout token moves invariant)
open Ranks (allEntries)

variable {A C x y : ℝ} {j : ℕ}

/-- Count a prescribed string immediately after each era of
length at least m+1 among the first N eras. -/
def occurrences (b : Logbook A C x) (m k N : ℕ) :=
  ∑ i ∈ Finset.range N, if m+1 ≤ b.length i ∧
    ∀ r : Fin k, b.word (i+(r.val+1)) = signature r then (1:ℝ) else 0

def block (m k : ℕ) (w : Marks (k+1)) :=
  if m+1 ≤ (w 0).1.1 ∧ ∀ r : Fin k, (w r.succ).1.2 = signature r then (1:ℝ) else 0

theorem block_eq (m k : ℕ) (z : Deviation.Pair) :
    block m k (readout (record (k+1)) z) =
      (after m (spell signature k)).indicator (fun _ => (1:ℝ)) z.1 := by
  have he : gaussMap z.1 ∈ spell signature k ↔
      ∀ r : Fin k, bit (gaussMap^[r.val+1] z.1) = signature r := by
    simp only [spell,letter,mem_ofPred_eq,Function.iterate_succ_apply]
    exact ⟨fun h r => h r r.isLt,fun h i hi => h ⟨i,hi⟩⟩
  simp only [block,readout,record,token,moves,Prod.map_fst,Fin.val_zero,Fin.val_succ,
    Function.iterate_zero_apply,indicator,after,mem_inter_iff,mem_preimage,he,longEra,mem_ofPred_eq]
  congr 1

theorem empirical (b : Logbook A C x) (c : Logbook A C y) (p : PairData x y) (m k : ℕ) :
    Tendsto (fun N => occurrences b m k N/N) atTop (𝓝 (γ.real (after m (spell signature k)))) := by
  have hb (w) : |block m k w| ≤ 1 := by unfold block; split <;> norm_num
  have h := p.windows b c Ranks.all_matched (k+1) _ hb
  simp only [block_eq] at h
  rw [integral_fun_fst,probReal_univ,one_smul] at h
  have hh : (∫ z, (after m (spell signature k)).indicator (fun _ => (1:ℝ)) z ∂γ)
      = γ.real (after m (spell signature k)) :=
    integral_indicator_one (after_meas m (Fresh.measurable_spell ..))
  rw [hh] at h
  apply h.congr
  intro n
  simp only [block,Letter.segment,Fin.val_zero,Fin.val_succ,Ranks.all_indices,
    show (allEntries n).card = n from Finset.card_range _,Nat.add_zero,occurrences]

def samplePrice (b : Logbook A C x) (m j N : ℕ) :=
  (occurrences b m (2*j) N + occurrences b m (2*j+1) N)/occurrences b m 0 N

theorem relative (b : Logbook A C x) (c : Logbook A C y) (p : PairData x y) (m k : ℕ) :
    Tendsto (fun N => occurrences b m k N/occurrences b m 0 N) atTop
      (𝓝 (γ.real (after m (spell signature k)) / γ.real (after m univ))) := by
  have h₀ := empirical b c p m 0
  rw [show spell signature 0 = univ by simp [spell]] at h₀
  refine ((empirical b c p m k).div h₀ (after_univ m).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The exact two-site error thresholds can be recovered from one
record using only bits and era lengths. First take the record limit,
then raise the conditioning threshold. -/
theorem measured (b : Logbook A C x) (c : Logbook A C y) (p : PairData x y) (hj : 0 < j) :
    ∃ F : ℕ → ℝ, (∀ m, Tendsto (samplePrice b m j) atTop (𝓝 (F m))) ∧
      Tendsto F atTop (𝓝 (Warning.error j)) := by
  rw [signature_price hj]
  refine ⟨_,?_,(conditional (Fresh.measurable_spell signature (2*j))).add
    (conditional (Fresh.measurable_spell signature (2*j+1)))⟩
  intro m
  exact ((relative b c p m (2*j)).add (relative b c p m (2*j+1))).congr fun n =>
    (add_div ..).symm

end
end Tidal.Balance
