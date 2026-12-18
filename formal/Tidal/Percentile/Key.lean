import Tidal.Science.Process
import Tidal.Scale.Interval

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

/-! Read one percentile to fixed accuracy from a sufficiently long word.
Choose a representative only for the proof, not for the observation. -/

variable {x y d : ℝ} {k : ℕ}

theorem rank_lip (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Ranks.rank x-Ranks.rank y| ≤ |x-y|/log 2 := by
  have hh {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      log (1+a)-log (1+b) ≤ |a-b| := by
    rw [← log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity : 0 < (1+a)/(1+b))).trans
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [le_abs_self (a-b),mul_nonneg (abs_nonneg (a-b)) hb]
  rw [Ranks.rank,Ranks.rank,← sub_div,abs_div,abs_of_pos log_two_pos]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  rw [abs_le]
  have ht := hh hy hx
  rw [abs_sub_comm] at ht
  exact ⟨by linarith only [ht],hh hx hy⟩

def spells (f : Fin k → ℕ) (x : ℝ) := Point x ∧ ∀ i : Fin k, digit x i = f i

def key (f : Fin k → ℕ) := Ranks.rank (Classical.epsilon (spells f))

def Fine (k : ℕ) (d : ℝ) :=
  ∀ f : Fin k → ℕ, ∀ x, spells f x → |key f-Ranks.rank x| ≤ d

theorem fine (hd : 0 < d) : ∃ k : ℕ, Fine k d := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(d*log 2)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨k,fun f x hx => ?_⟩
  let y := Classical.epsilon (spells f)
  have hy : spells f y := Classical.epsilon_spec (show ∃ z, spells f z from ⟨x,hx⟩)
  have he : Agree k x y := by
    intro j hj
    apply PNat.eq
    rw [hx.1.nat_digit,hy.1.nat_digit]
    exact (hx.2 ⟨j,hj⟩).trans (hy.2 ⟨j,hj⟩).symm
  have hl := Scale.decay x 0 k
  rw [Nat.zero_add,show len x 0 = 1 by simp [len,gaussPrefixLength,gaussDenoms]] at hl
  apply (rank_lip hy.1.1.1.le hx.1.1.1.le).trans
  rw [abs_sub_comm,div_le_iff₀ log_two_pos]
  apply (Watch.diameter hx.1 hy.1 he).trans
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^k by positivity)
  exact hl.trans ((div_lt_iff₀ (mul_pos hd log_two_pos)).mp hk).le

def pair (a : Marks k) := (key fun i => (a i).1.1,key fun i => (a i).2.1)

theorem Fine.pair_close (h : Fine k d) {p : Pair} (hp : Valid p) :
    let a := pair (readout (Deviation.record k) p)
    |a.1-Ranks.rank p.1| ≤ d ∧ |a.2-Ranks.rank p.2| ≤ d :=
  ⟨h _ _ ⟨hp.1,fun _ => rfl⟩,h _ _ ⟨hp.2,fun _ => rfl⟩⟩

end
end Tidal.Percentile
