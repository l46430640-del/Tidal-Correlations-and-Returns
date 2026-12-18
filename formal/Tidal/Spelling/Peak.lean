import Tidal.Spelling.Product
import Tidal.Alternation.Start

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

/-- The maximum length of the phase set over words with k ones. -/
def peak (k : ℕ) := sSup {r : ℝ | ∃ (u : ℕ → Bool) (n : ℕ), tally u n = k ∧ mass u n = r}

variable {k n : ℕ} {u : ℕ → Bool}

theorem below (h : tally u n = k) : mass u n ≤ peak k := by
  refine le_csSup ?_ ⟨u,n,h,rfl⟩
  exact ⟨1,by rintro _ ⟨v,m,_,rfl⟩; exact ceiling v m⟩

theorem exact_peak (k : ℕ) : peak k = mass alternating (2*k-1) := by
  refine le_antisymm (csSup_le ⟨_,_,_,odd_tally k,rfl⟩ ?_) (below (odd_tally k))
  rintro _ ⟨u,n,he,rfl⟩
  have h := Alternation.maximal u n
  rw [he,Alternation.stroke_eq] at h
  exact h

theorem winner (k : ℕ) :
    ∃ (u : ℕ → Bool) (n : ℕ), n ≤ 2*k ∧ tally u n = k ∧ (n = 0 ∨ u (n-1) = true) ∧
      mass u n = peak k := by
  refine ⟨_,_,by omega,odd_tally k,?_,(exact_peak k).symm⟩
  right
  rw [alternating,decide_eq_true_eq]
  omega

theorem bounds (k : ℕ) : peak k ∈ Icc ((7/20:ℝ)^k/2) (2*(13/20:ℝ)^k) := by
  refine ⟨(mass_bounds _ _).1.trans (below (tally_true k)),?_⟩
  obtain ⟨u,n,_,ht,_,he⟩ := winner k
  rw [← he]
  exact (mass_bounds u n).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (ht.symm.trans_le (tally_le _ _))) two_pos.le)

theorem peak_pos (k : ℕ) : 0 < peak k := lt_of_lt_of_le (by positivity) (bounds k).1

theorem peak_le (k : ℕ) : peak k ≤ 1 := by
  obtain ⟨u,n,_,_,_,he⟩ := winner k
  exact he.symm.trans_le (ceiling ..)

end
end Tidal.Spelling
