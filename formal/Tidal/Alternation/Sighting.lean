import Tidal.Alternation.Wait

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Deviation Crossover
open Spelling (peak rate rate_pos)
open scoped Classical ENNReal

/-- All the tested positions are strictly before N. -/
def seen (b : ℕ → Bool) (N k : ℕ) :=
  ∃ i, i+(2*k-1) ≤ N ∧ ∀ j < 2*k-1, b (i+j) = Spelling.alternating j

def longest (b : ℕ → Bool) (N : ℕ) := Nat.findGreatest (seen b N) N

variable {b : ℕ → Bool} {x : ℝ} {N k : ℕ}

theorem seen.le (h : seen b N k) : k ≤ longest b N :=
  Nat.le_findGreatest (P := seen b N) (by obtain ⟨i,hi,_⟩ := h; omega) h

theorem witnessed (b : ℕ → Bool) (N : ℕ) : seen b N (longest b N) :=
  Nat.findGreatest_spec (P := seen b N) (Nat.zero_le N) ⟨0,by omega,by intro j hj; omega⟩

theorem at_phase (i k : ℕ) :
    gaussMap^[i] x ∈ stroke k ↔
      ∀ j < 2*k-1, Letter.bits x (i+j) = Spelling.alternating j := by
  rw [stroke_eq]
  simp only [Fresh.spell,mem_ofPred_eq,Subsequence.letter,Letter.bits,
    Nat.add_comm i,Function.iterate_add_apply]

def small (k : ℕ) := ⌊exp (rate*k)/k^2⌋₊
def big (k : ℕ) := ⌈exp (rate*k)*k⌉₊

theorem fast :
    ∀ᵐ x ∂phase, ∀ᶠ k in atTop, x ∉ found k (small k) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  apply bc ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 96)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hf : (small k:ℝ) ≤ exp (rate*k)/k^2 := Nat.floor_le (by positivity)
  rw [← ofReal_measureReal (measure_ne_top γ _)]
  apply ENNReal.ofReal_le_ofReal
  refine (early k _).trans ?_
  calc
    _ ≤ exp (rate*k)/k^2 * (2*(48*exp (-rate*k))) :=
      mul_le_mul hf (mul_le_mul_of_nonneg_left (Spelling.exponential k).2 two_pos.le)
        (mul_nonneg two_pos.le (Spelling.peak_pos k).le) (by positivity)
    _ = _ := by rw [neg_mul,exp_neg]; field_simp; norm_num

theorem slow :
    ∀ᵐ x ∂phase, ∀ᶠ k in atTop, x ∉ missed k (big k) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  apply bc (exp_summable (by norm_num : (0:ℝ) < 1/(192*384)))
  filter_upwards with k
  rw [← ofReal_measureReal (measure_ne_top γ _)]
  refine ENNReal.ofReal_le_ofReal ((late k _).2.trans (exp_le_exp.mpr ?_))
  have h : exp (rate*k)*(k:ℝ) ≤ (big k:ℝ) := Nat.le_ceil _
  have hp := mul_le_mul (Spelling.exponential k).1 h (by positivity) (Spelling.peak_pos k).le
  rw [neg_mul,exp_neg,show (exp (rate*k))⁻¹/384*(exp (rate*k)*k) = k/384 by field_simp] at hp
  linarith only [hp]

def Times (b : ℕ → Bool) :=
  ∀ᶠ k in atTop, ∀ N : ℕ,
    (seen b N k → exp (rate*k)/k^2 < N) ∧
    (4*exp (rate*k)*k^2 ≤ N → seen b N k)

theorem times : ∀ᵐ x ∂phase, Times (Letter.bits x) := by
  filter_upwards [fast,slow] with x hf hs
  filter_upwards [hf,hs,eventually_gt_atTop 0] with k ha hb hk N
  constructor
  · rintro ⟨i,hi,he⟩
    by_contra! hv
    have hu : N ≤ small k := Nat.le_floor hv
    exact ha ⟨i,by omega,(at_phase _ _).mpr he⟩
  intro hN
  obtain ⟨i,hi,he⟩ := passed hb
  refine ⟨i,hi.trans ?_,(at_phase _ _).mp he⟩
  have hp := rate_pos
  have hj : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (big k:ℝ) ≤ 2*(exp (rate*k)*k) := by
    have ht : 1 ≤ exp (rate*k)*k := one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) hj
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (rate*k)*(k:ℝ))).le.trans
      (by linarith)
  have ht : ((2*k-1:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast Nat.sub_le (2*k) 1
  rw [← Nat.cast_le (α := ℝ),Nat.cast_mul]
  exact (mul_le_mul hu ht (Nat.cast_nonneg _) (by positivity)).trans
    ((by ring : _ = 4*exp (rate*k)*k^2).trans_le hN)

end
end Tidal.Alternation
