import Tidal.Trim.Strong

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! A digit exceeds every fixed multiple of the total trimmed scale
infinitely often. Sum the losses in survival probability directly;
the comparison telescopes in log log. -/

def avoid (K : ℕ → ℕ) (N n : ℕ) :=
  {x | ∀ j < n, N ≤ j → digit x j ≤ K j}
def survive (K : ℕ → ℕ) (N : ℕ) := {x | ∀ j ≥ N, digit x j ≤ K j}

theorem avoid_step (K : ℕ → ℕ) {N n : ℕ} (hn : N ≤ n) :
    avoid K N (n+1) = avoid K N n \ hit n (K n) := by
  ext x
  refine ⟨fun hx => ⟨fun j hj => hx _ (by omega),
    fun h => (hx _ (Nat.lt_succ_self _) hn).not_gt h⟩,?_⟩
  rintro ⟨hx,hy⟩ j hj he
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
  · exact hx _ h he
  subst j; exact le_of_not_gt hy

theorem avoid_history (K : ℕ → ℕ) (N n : ℕ) : History n (avoid K N n) := by
  constructor
  · simp only [avoid,ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun _ => measurableSet_le (mdigit _) measurable_const
  intro x y hx hy ha
  have he (i) (hi : i < n) : digit x i = digit y i := by
    rw [← hx.nat_digit,← hy.nat_digit,ha i hi]
  exact ⟨fun h i hi he' => by rw [← he i hi]; exact h i hi he',
    fun h i hi he' => by rw [he i hi]; exact h i hi he'⟩

theorem decrement (K : ℕ → ℕ) {N n : ℕ} (hn : N ≤ n) :
    phase.real (avoid K N (n+1)) + phase.real (survive K N) * (1/(K n+1:ℝ)) ≤
      phase.real (avoid K N n) := by
  have h1 := ((avoid_history K N n).next (K n)).1
  have h2 : survive K N ⊆ avoid K N n := fun _ h j _ => h j
  have h3 := measureReal_mono (μ := phase) h2 (measure_ne_top _ _)
  rw [avoid_step _ hn]
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_right h3
    (by positivity : (0:ℝ) ≤ 1/(K n+1:ℝ))).trans h1)).trans_eq
    (measureReal_sdiff_add_inter (mhit ..) (measure_ne_top _ _))

def largeCap (C : ℕ) (n : ℕ) := ⌊(C:ℝ)*(size n*log (size n))⌋₊
def potential (n : ℕ) := log (log (size n))

theorem potential_step (C n : ℕ) :
    potential (n+1)-potential n ≤ ((C:ℝ)+1)*(1/((largeCap C n:ℝ)+1)) := by
  have hp := size_pos n
  have hl := log_size_pos n
  have h1 := log_le_sub_one_of_pos (div_pos (log_size_pos (n+1)) hl)
  rw [log_div (log_size_pos _).ne' hl.ne',div_sub_one hl.ne',size_succ] at h1
  have ht : 1 ≤ size n*log (size n) := by
    have he := one_sub_inv_le_log_of_pos hp
    have hf := mul_le_mul_of_nonneg_left he hp.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at hf
    linarith [size_le n]
  have hb : (largeCap C n:ℝ)+1 ≤ ((C:ℝ)+1)*(size n*log (size n)) := by
    unfold largeCap
    linarith only [ht,Nat.floor_le (show 0 ≤ (C:ℝ)*(size n*log (size n)) by positivity)]
  unfold potential
  rw [size_succ]
  refine h1.trans ((div_le_div_of_nonneg_right (log_step hp).2 hl.le).trans ?_)
  rw [div_div,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hb

theorem survival_zero (C N : ℕ) : phase (survive (largeCap C) N) = 0 := by
  let K := largeCap C
  let p := phase.real (survive K N)
  by_contra hn
  have hp : 0 < p := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have h (n : ℕ) (he : N ≤ n) :
      p*(potential n - potential N) ≤ ((C:ℝ)+1)*(1-phase.real (avoid K N n)) := by
    induction n,he using Nat.le_induction with
    | base =>
      rw [sub_self,mul_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr measureReal_le_one)
    | succ n he ih =>
      have hs := mul_le_mul_of_nonneg_left (potential_step C n) hp.le
      have hd := mul_le_mul_of_nonneg_left (decrement K he) (by positivity : (0:ℝ) ≤ (C:ℝ)+1)
      dsimp only [K,p] at *
      linarith only [hs,hd,ih]
  have ht : Tendsto potential atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp size_top)
  obtain ⟨n,he,hh⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop (potential N + ((C:ℝ)+1)/p)))).exists
  have hh' := (div_lt_iff₀ hp).mp (lt_sub_iff_add_lt'.mpr hh)
  have hi := mul_le_mul_of_nonneg_left (measureReal_nonneg (μ := phase) (s := avoid K N n))
    (by positivity : (0:ℝ) ≤ (C:ℝ)+1)
  linarith only [hi,h n he,hh']

def Unlimited (x : ℝ) : Prop := ∀ C : ℝ, ∃ᶠ n in atTop, C*normFactor n < raw x n

theorem unlimited : ∀ᵐ x ∂phase, Unlimited x := by
  have hs : ∀ᵐ x ∂phase, ∀ C N : ℕ, x ∉ survive (largeCap C) N := by
    refine ae_all_iff.mpr fun C => ae_all_iff.mpr fun N => ae_iff.mpr ?_
    simpa only [not_not] using! survival_zero C N
  filter_upwards [hs] with x hx C
  obtain ⟨B,hB⟩ := exists_nat_gt C
  refine frequently_atTop.mpr fun N => ?_
  have h := hx B N
  change ¬ ∀ j ≥ N, digit x j ≤ largeCap B j at h
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  have hm := Nat.lt_of_floor_lt he
  refine ⟨j+1,by omega,?_⟩
  have hf : 0 ≤ normFactor (j+1) :=
    (show 0 = normFactor 0 by simp [normFactor]).le.trans (factor_mono (Nat.zero_le _))
  have hi := mul_le_mul hB.le (factor_mono (Nat.le_succ (j+1))) hf (Nat.cast_nonneg _)
  have ht : normFactor (j+1+1) = size j * log (size j) := by simp [normFactor,size]; ring_nf
  rw [ht] at hi
  rw [raw_succ]
  exact (hi.trans_lt hm).trans_le (le_add_of_nonneg_left (by unfold raw; positivity))

end
end Tidal.Trim
