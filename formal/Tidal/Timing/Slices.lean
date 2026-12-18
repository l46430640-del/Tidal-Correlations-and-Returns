import Tidal.Timing.Events

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! On a fixed initial area slice the discrepancy between the log
area clock and the digit clock is logarithmic in the era index. No
pointwise limit with an orbit-dependent remainder is used. -/

open Crossover

def reading (a : Train) (j : ℕ → ℕ) (k : ℕ) := log (a.T (j k))
def constant (C A : ℝ) := 2*|log A| + 4*|C| + 42
def Close (K : ℝ) (x : ℝ) (F : ℕ → ℝ) := ∀ k, |F k-time x k| ≤ K*log (size k)

theorem constant_pos (C A : ℝ) : 0 < constant C A := by unfold constant; positivity

theorem time_bound {M x : ℝ} (hm : 0 ≤ M) (hx : Calm M x) (k : ℕ) :
    time x k ≤ M*size k := by
  have he := hx 0 k
  rw [Nat.zero_add,show Q x 0 = 1 from rfl,log_one,mul_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by
    simp only [size,Nat.cast_zero,zero_add]; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hm)

theorem absorb {K D : ℝ} (hk : 0 ≤ K) (k : ℕ) :
    K + D*log (size k) ≤ (2*K+D)*log (size k) := by
  have h1 : 1/2 ≤ log (size k) := by
    have he := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (size_le k)]
  linarith only [mul_le_mul_of_nonneg_left h1 hk]

variable {a : Train} {x : ℝ} {j : ℕ → ℕ} {C M K A : ℝ}

namespace Chain
variable (h : Chain a x j C)
include h

theorem time_gt (i : ℕ) : 1 < a.T i := one_lt_two.trans_le (h.late.sizes i).1

theorem positive (k : ℕ) : 0 < reading a j k := log_pos (h.time_gt _)

theorem slice (i : ℕ) : Flux.Rough C (State.chart a.o (a.z i)) :=
  h.rough _ ((strictMono_nat_of_lt_succ (fun n => (a.chain n).ordered)).monotone (Nat.zero_le i))

theorem lower (i : ℕ) : Flux.lower (a.T i) ≤ a.H i := by
  have he := (h.slice i).density.trans (State.n_le _)
  rw [Flux.chart_h (a.starts i)] at he
  exact he

theorem comparison (k : ℕ) :
    reading a j k ≤ time x k + constant C (a.T 0) ∧
    time x k ≤ reading a j k + constant C (a.T 0) + 3*log (reading a j k) := by
  have hp := zero_lt_one.trans (h.time_gt (j k))
  have hl := log_pos (h.time_gt (j k))
  have hh := energy_pos (a := a) (j k)
  have he := abs_le.mp (h.energy_time k)
  have h1 := log_le_sub_one_of_pos (mul_pos hp hh)
  rw [log_mul hp.ne' hh.ne'] at h1
  have hs := h.lower (j k)
  unfold Flux.lower at hs
  have h2 := log_le_log (by positivity) hs
  rw [log_div one_ne_zero (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hp.ne',log_pow] at h2
  push_cast at h2
  unfold reading constant
  constructor <;> linarith only [he.1,he.2,h1,h2,h.late.energy (j k),abs_nonneg C,le_abs_self C,
    le_abs_self (log (a.T 0)),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem exp_control (k : ℕ) :
    time x k ≤ 2*reading a j k + constant C (a.T 0) := by
  have hp := zero_lt_one.trans (h.time_gt (j k))
  have hh : 1/(a.T (j k))^2 ≤ a.H (j k) :=
    ((div_le_iff₀ (by positivity)).mpr (h.late.speed _)).trans (a.vlt _).le
  have he := log_le_log (by positivity) hh
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at he
  push_cast at he
  unfold reading constant
  linarith only [he,(abs_le.mp (h.energy_time k)).2,abs_nonneg C,le_abs_self (log (a.T 0))]

theorem growth (hm : 0 ≤ M) (hx : Calm M x) (k : ℕ) :
    log (reading a j k) ≤ M+constant C (a.T 0)+log (size k) := by
  let B := constant C (a.T 0)
  have hb : 0 < B := constant_pos ..
  have he : reading a j k ≤ (M+B)*size k :=
    (h.comparison k).1.trans (by
      rw [add_mul]
      exact add_le_add (time_bound hm hx k) (le_mul_of_one_le_right hb.le
        (one_le_two.trans (size_le k))))
  have ht := log_le_log (h.positive k) he
  rw [log_mul (by positivity) (size_pos k).ne'] at ht
  have h1 : log (M+B) ≤ M+B := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  exact ht.trans (add_le_add h1 le_rfl)

theorem close (hm : 0 ≤ M) (hx : Calm M x) :
    Close (2*(4*constant C (a.T 0)+3*M)+3) x (reading a j) := by
  intro k
  have hb := constant_pos C (a.T 0)
  refine le_trans ?_ (absorb (by positivity) k)
  rw [abs_le]
  constructor <;> linarith only [(h.comparison k).1,(h.comparison k).2,
    h.growth hm hx k,hb,hm,log_size_pos k]

end Chain

variable {F : ℕ → ℝ}

theorem Close.upper (he : Close K x F) (hk : 0 ≤ K) (hm : 0 ≤ M) (hx : Calm M x) (i : ℕ) :
    F i ≤ (M+K)*size i := by
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (size_pos i)) hk
  linarith only [hl,hk,(abs_le.mp (he i)).2,time_bound hm hx i]

theorem Close.change (he : Close K x F) {G : ℕ → ℝ} {b : ℝ}
    (hg : ∀ i, |G i-F i| ≤ b*log (size i)) : Close (K+b) x G := by
  intro i
  refine (abs_sub_le _ (F i) _).trans ?_
  linarith only [he i,hg i]

theorem Chain.clock (h : Chain a x j C) (hm : 0 ≤ M) (hx : Calm M x)
    {D : ℝ} (hd : 0 ≤ D) (he : ∀ k, |F k-reading a j k| ≤ D*(1+log (reading a j k))) :
    Close (2*(4*constant C (a.T 0)+3*M)+3 + (2*(D*(1+M+constant C (a.T 0)))+D)) x F := by
  apply (h.close hm hx).change
  intro k
  have hb := constant_pos C (a.T 0)
  refine (he k).trans (le_trans ?_ (absorb (by positivity) k))
  linarith only [mul_le_mul_of_nonneg_left (h.growth hm hx k) hd]

theorem Chain.uniform_late (h : Chain a x j C) (k : ℕ) :
    k ≤ (a.T (j k):ℝ) := by
  have hm : ∀ m : ℕ, (m:ℝ) ≤ a.T m := by
    intro m
    induction m with
    | zero => exact (Nat.cast_zero (R := ℝ)).le.trans (zero_lt_one.trans (h.time_gt _)).le
    | succ m ih =>
      obtain ⟨ht,_,hb,_⟩ := h.late.sizes m
      have hh := h.late.spacing m ht hb
      rw [Nat.cast_succ]
      linarith
  exact (Nat.cast_le.mpr (h.increasing.id_le k)).trans (hm _)

end
end Tidal.Timing
