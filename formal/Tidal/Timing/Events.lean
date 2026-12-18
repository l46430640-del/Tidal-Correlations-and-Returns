import Tidal.Watch.Uniform

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! Event zero terminates the initial incomplete era. Its successor
is zero number three, the first entrance used for the clock.
The energy error below is uniform in the observation index, even
for distinct initial phases on the same area slice. -/

variable {a : Train} {x : ℝ} {j : ℕ → ℕ} {C : ℝ}

structure Chain (a : Train) (x : ℝ) (j : ℕ → ℕ) (C : ℝ) : Prop extends Code a x j where
  increasing : StrictMono j
  late : a.Late (4*C) (3/2)
  rough : ∀ t, a.z 0 ≤ t → Flux.Rough C (State.chart a.o t)

theorem chain {σ l : ℝ} {u : Flux.Base} (hf : Family C σ u) (hl : l ∈ selected C σ u)
    (ha : Launch a (datum u l)) : ∃ j, Chain a (record u l) j C := by
  obtain ⟨j,hj,h⟩ := hf.code hl ha
  refine ⟨j,h,hj,(hf.eligible.regular hl.1.1 ha).toLate,?_⟩
  intro t ht
  rw [ha.zero] at ht
  have hh := (hl.1.1 t ht).2
  rwa [Flux.path ha.start ha.chart_zero ht] at hh

namespace Chain
variable (h : Chain a x j C)
include h

theorem at_next (k : ℕ) : Shadow.phase a.r (j k+1) = gaussMap^[k] x := by
  have he := h.late.regular.reciprocal (j k)
  rw [if_neg (h.right k).not_ge,h.rank] at he
  exact (add_left_cancel he).symm

theorem first : Shadow.phase a.r 3 = x := by
  simpa [h.initial] using h.at_next 0

theorem point : Point x := by
  rw [← h.first]
  exact ⟨h.late.regular.exactPhase _,h.late.regular.irrational _⟩

theorem event (k : ℕ) : j k+1 = h.late.regular.enter 3 k := by
  induction k with
  | zero => rw [h.initial]; rfl
  | succ k ih =>
    have hs := h.late.regular.enter_strict 3 (Nat.lt_succ_self k)
    have hu := h.increasing (Nat.lt_succ_self k)
    have hd := (h.late.regular.era 3 k).1
    rw [h.first,← h.lengths] at hd
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem denominators : Entropy.digits x = h.late.regular.digits 3 := by
  conv_lhs => rw [← h.first,h.late.regular.code,digits_code]

theorem code_sum (k : ℕ) : j k = 2 + ∑ i ∈ Finset.range k, digit x i := by
  induction k with
  | zero => simpa using h.initial
  | succ k ih =>
    have hd : j (k+1)-j k = digit x k := h.lengths k
    have hs := h.increasing (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_eq_add_one] at *
    omega

omit h in
theorem energy_pos (i : ℕ) : 0 < a.H i := (a.vpos i).trans (a.vlt i)

theorem step (i : ℕ) : log (a.H i)-log 3 ≤ log (a.H (i+1)) ∧
    log (a.H (i+1)) ≤ log (a.H i) := by
  have hs := (energy_step (a.vpos i) (a.vlt i) (a.vlt (i+1)) (h.late.bound i)
    (closed a.r i)).1
  have he := (le_div_iff₀ (energy_pos (a := a) _)).mp hs
  rw [one_div,inv_mul_eq_div] at he
  have hp := energy_pos (a := a) i
  rw [← log_div hp.ne' (by norm_num)]
  exact ⟨log_le_log (by positivity) he,log_le_log (energy_pos (a := a) _)
    (a.o.h_le (a.starts _) (a.chain i).ordered.le)⟩

theorem initial_energy : -2*log (a.T 0) - 6 ≤ log (a.H 3) := by
  have ht : 0 < a.T 0 := by linarith [(h.late.sizes 0).1]
  have hp : 1/(a.T 0)^2 ≤ a.H 0 :=
    ((div_le_iff₀ (by positivity)).mpr (h.late.speed 0)).trans (a.vlt 0).le
  have he := log_le_log (by positivity) hp
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at he
  push_cast at he
  linarith only [he,(h.step 0).1,(h.step 1).1,(h.step 2).1,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem energy_time (k : ℕ) :
    |log (a.H (j k)) + time x k| ≤ 2*log (a.T 0)+32 := by
  have he := h.late.clock 3 k
  rw [← h.event,← h.denominators] at he
  have hb : a.B (3/2) 3 ≤ 1 := exp_le_one_iff.mpr (by linarith [(h.late.sizes 3).1])
  have hl := log_nonpos (energy_pos (a := a) 3).le (h.late.h_le 3)
  have hu := log_nonneg (show 1 ≤ a.T 0 by linarith [(h.late.sizes 0).1])
  change |log (a.H (j k+1))-log (a.H 3)+time x k| ≤ _ at he
  rw [abs_le] at he ⊢
  obtain ⟨h1,h2⟩ := h.step (j k)
  constructor <;> linarith only [he.1,he.2,hb,h1,h2,h.initial_energy,hl,hu,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem raw_position {k i : ℕ} (hi : j k < i) (hi' : i ≤ j (k+1)) :
    q a.r i = 1 + (j (k+1)-i : ℕ) + gaussMap^[k+1] x := by
  have he := h.late.regular.run i (j (k+1)-i) (by
    intro m hm
    exact h.inside k _ (by omega) (by omega))
  rw [Nat.add_sub_of_le hi',h.rank] at he
  linarith

theorem digit_pos (k : ℕ) : 0 < digit x k := by
  rw [← h.point.nat_digit]
  exact (digits x k).pos

theorem members (k : ℕ) (v : ℝ) :
    (∃ i, j k < i ∧ i ≤ j (k+1) ∧ q a.r i = v) ↔
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ digit x k ∧ d + gaussMap^[k+1] x = v) := by
  have he : j (k+1)-j k = digit x k := h.lengths k
  constructor
  · rintro ⟨i,hi,hi',rfl⟩
    refine ⟨j (k+1)-i+1,by omega,by omega,?_⟩
    rw [h.raw_position hi hi']
    push_cast
    ring
  rintro ⟨d,hd,hd',rfl⟩
  let i := j (k+1)+1-d
  have hi : j k < i := by unfold i; omega
  have hu : i ≤ j (k+1) := by unfold i; omega
  refine ⟨i,hi,hu,?_⟩
  rw [h.raw_position hi hu,show 1 + ((j (k+1)-i : ℕ):ℝ) = d by
    exact_mod_cast (show 1+(j (k+1)-i) = d by unfold i; omega)]

end Chain

end
end Tidal.Timing
