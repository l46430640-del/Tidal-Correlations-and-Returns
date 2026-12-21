import Tidal.Tube.Critical

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The geometric mean spacing of accidental matches, at the critical
tolerance, is intrinsic even though no upper bound on a gap is assumed. -/

open Letter Recurrence

variable {A C A' C' x y : ℝ} {b : Logbook A C x} {r : Logbook A' C' y}

def matchEra (b : Logbook A C x) (r : Logbook A' C' y) (j : ℕ) :=
  sInf {a : ℕ | j < count b r (power 1) a}

def LogLaw (b : Logbook A C x) (r : Logbook A' C' y) :=
  Tendsto (fun n => (count b r (power 1) n:ℝ)/log n) atTop (𝓝 coefficient)

theorem LogLaw.series (h : LogLaw b r) (j : ℕ) :
    ∃ i, matchEra b r j = i+1 ∧ |residuals b r i| ≤ power 1 i ∧
      count b r (power 1) i = j ∧ count b r (power 1) (i+1) = j+1 := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (count b r (power 1)) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (Tendsto.pos_mul_atTop coefficient_pos h ht).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn using
      div_mul_cancel₀ _ hn.ne'
  have hg : j < count b r (power 1) (matchEra b r j) :=
    Nat.sInf_mem (s := {a : ℕ | j < count b r (power 1) a})
      (hu.eventually (eventually_gt_atTop j)).exists
  cases he : matchEra b r j with
  | zero => simp [he,count] at hg
  | succ i =>
    have hi : count b r (power 1) i ≤ j := by
      by_contra! hlt
      have hv : matchEra b r j ≤ i := Nat.sInf_le (s := {a | j < count b r (power 1) a}) hlt
      omega
    have heq : count b r (power 1) (i+1) = count b r (power 1) i +
        if |residuals b r i| ≤ power 1 i then 1 else 0 := by
      simp only [count,Finset.range_add_one,Finset.filter_insert]
      split <;> simp
    rw [he] at hg
    split at heq
    · exact ⟨i,rfl,by assumption,by omega,by omega⟩
    omega

variable (h : LogLaw b r)
include h

theorem LogLaw.era (j : ℕ) :
    j < matchEra b r j ∧ count b r (power 1) (matchEra b r j) = j+1 := by
  obtain ⟨i,he,_,_,hc⟩ := h.series j
  have hi : count b r (power 1) (i+1) ≤ i+1 :=
    (Finset.card_filter_le ..).trans (Finset.card_range _).le
  rw [he]
  exact ⟨by omega,hc⟩

theorem LogLaw.expansion :
    Tendsto (fun j => log (matchEra b r j)/j) atTop (𝓝 coefficient⁻¹) := by
  have hu : Tendsto (matchEra b r) atTop atTop :=
    tendsto_atTop_mono (fun j => (h.era j).1.le) tendsto_id
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hu)
  have hh := (Tendsto.comp h hu).sub (ht.const_div_atTop 1)
  rw [sub_zero] at hh
  refine (hh.inv₀ coefficient_pos.ne').congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,(h.era j).2,Nat.cast_add,Nat.cast_one,← sub_div,
    add_sub_cancel_right,inv_div]

theorem LogLaw.spacing :
    Tendsto (fun n : ℕ => (∏ j ∈ Finset.range n,
      (matchEra b r (j+1):ℝ) / matchEra b r j) ^ (1/(n:ℝ))) atTop
        (𝓝 (exp coefficient⁻¹)) := by
  have hp (j : ℕ) : (0:ℝ) < matchEra b r j := by
    exact_mod_cast Nat.zero_lt_of_lt (h.era j).1
  have he (n : ℕ) : (∏ j ∈ Finset.range n, (matchEra b r (j+1):ℝ) / matchEra b r j) =
      (matchEra b r n:ℝ) / matchEra b r 0 := by
    induction n with
    | zero => simp [div_self (hp 0).ne']
    | succ n ih => rw [Finset.prod_range_succ,ih,mul_comm,div_mul_div_cancel₀ (hp n).ne']
  have hh := h.expansion.sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (log (matchEra b r 0)))
  rw [sub_zero] at hh
  refine hh.rexp.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [he,rpow_def_of_pos (div_pos (hp n) (hp 0)),log_div (hp n).ne' (hp 0).ne',
    ← sub_div,mul_one_div]

omit h in
theorem spacing_interval :
    exp coefficient⁻¹ ∈ Ioo (662000000:ℝ) 665000000 := by
  have hl : (20.313:ℝ) < coefficient⁻¹ := by
    rw [← one_div,lt_div_iff₀ coefficient_pos]
    linarith only [coefficient_decimal.2]
  have hu : coefficient⁻¹ < (20.3137:ℝ) := by
    rw [← one_div,div_lt_iff₀ coefficient_pos]
    linarith only [coefficient_decimal.1]
  constructor
  · refine lt_trans (b := (3:ℝ)^33/2^23) (by norm_num) ?_
    rw [← log_lt_log_iff (by positivity) (exp_pos _),log_exp,log_div (by positivity)
      (by positivity),log_pow,log_pow]
    norm_num
    linarith only [hl,log_three_lt_d9,log_two_gt_d9]
  · refine lt_trans (b := (3:ℝ)^86/2^107) ?_ (by norm_num)
    rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp,log_div (by positivity)
      (by positivity),log_pow,log_pow]
    norm_num
    linarith only [hu,log_three_gt_d9,log_two_lt_d9]

end
end Tidal.Tube
