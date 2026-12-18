import Tidal.Resolution.Density
import Tidal.Echo.Resolution

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

/-- Compare the actual perturbation and the distance of the phases.
The order of the phases will not matter for these estimates. -/
structure Near (L x y ε : ℝ) : Prop where
  bound : 1 ≤ L
  left : Point x
  right : Point y
  pos : 0 < ε
  lower : ε ≤ L*|x-y|
  upper : |x-y| ≤ L*ε

variable {x y L ε : ℝ} {n : ℕ}

theorem Near.symm (h : Near L x y ε) : Near L y x ε :=
  ⟨h.bound,h.right,h.left,h.pos,by rw [abs_sub_comm]; exact h.lower,
    by rw [abs_sub_comm]; exact h.upper⟩

theorem Near.distinct (h : Near L x y ε) : x ≠ y := by
  intro he
  have hv := h.pos.trans_le h.lower
  simp [he] at hv

theorem Near.spec (h : Near L x y ε) :
    Agree (splitAt x y) x y ∧ First (fun i => digit x i ≠ digit y i) (splitAt x y) := by
  have hd := Echo.diverge h.left h.right h.distinct
  refine ⟨hd.1,hd.2,fun i hi he => he ?_⟩
  rw [← h.left.nat_digit,← h.right.nat_digit,hd.1 i hi]

theorem Near.swap (h : Near L x y ε) : splitAt y x = splitAt x y :=
  first_eq (P := fun i => digit y i ≠ digit x i)
    ⟨Ne.symm h.spec.2.1,fun _ hi hh => h.spec.2.2 _ hi (Ne.symm hh)⟩

theorem Near.small (h : Near L x y ε) (ha : Agree n x y) :
    Q x n ^ 2 * ε ≤ L := by
  have ht := h.lower.trans (mul_le_mul_of_nonneg_left
    ((Watch.diameter h.left h.right ha).trans (len_bounds _ _).2)
    (zero_le_one.trans h.bound))
  rw [mul_one_div,le_div_iff₀ (pow_pos (Q_pos ..) _),mul_comm] at ht
  exact ht

/-- The endpoints of the cylinder with one additional common digit are
protected by two further digits of either record. -/
theorem Near.large (h : Near L x y ε) (hd : digit x n ≠ digit y n) :
    1 ≤ 16*L*(Q x (n+3) ^ 2 * ε) := by
  have ht : exp (-sum x (n+1+2)) ≤ 4*|x-y| := by
    by_contra! hn
    exact hd (Watch.cylinder_step h.left (Watch.Horizon.inside h.left hn)
      (Nat.lt_succ_self n)).2.2.2.symm
  have hh : exp (sum x (n+1+2)) ≤ 4*Q x (n+3)^2 := by
    refine (exp_le_exp.mpr (h.left.logQ _).2).trans_eq ?_
    rw [exp_add,two_mul,two_mul,exp_add,exp_add,exp_log (Q_pos ..),exp_log (by norm_num)]
    ring
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at ht
  refine (ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left h.upper (by norm_num)) hh
    (exp_pos _).le (by have := h.pos; have := one_pos.trans_le h.bound; positivity))).trans_eq ?_
  ring

theorem above (hε : 0 < ε) : 1 ≤ ε * Q x n ^ 2 ↔ m ε ≤ time x n := by
  have hq := Q_pos x n
  rw [← log_le_log_iff one_pos (by positivity),log_mul hε.ne' (by positivity),log_pow,log_one]
  unfold m time
  push_cast
  constructor <;> intro <;> linarith

theorem alarm_first (x : ℝ) (hε : 0 < ε) :
    First (fun i => 1 ≤ ε*Q x i^2) (alarm x ε) := by
  have he := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (Resolution.denom_top x)).const_mul_atTop hε
  have hh : {n | 1 ≤ ε*Q x n^2}.Nonempty :=
    (he.eventually (eventually_ge_atTop 1)).exists
  exact ⟨Nat.sInf_mem hh,fun _ hi ha => hi.not_ge (Nat.sInf_le ha)⟩

theorem Near.clock (h : Near L x y ε) :
    time x (splitAt x y) - log L ≤ m ε ∧
    m ε ≤ time x (splitAt x y+3) + log L + 4*log 2 := by
  have hp := h.pos
  have he := one_pos.trans_le h.bound
  have hq := Q_pos x (splitAt x y)
  have hr := Q_pos x (splitAt x y+3)
  have ha := log_le_log (by positivity) (h.small h.spec.1)
  have hb := log_le_log one_pos (h.large h.spec.2.1)
  rw [log_mul (by positivity) hp.ne',log_pow] at ha
  rw [log_one,log_mul (by positivity) (by positivity),log_mul (by positivity) he.ne',
    log_mul (by positivity) hp.ne',log_pow,show (16:ℝ) = 2^4 by norm_num,log_pow] at hb
  push_cast at ha hb
  unfold time m
  constructor <;> linarith only [ha,hb]

def slack (L : ℝ) := 9 + log L/log 2

/-- The accuracy in era numbers is bounded, even for atypical pairs. -/
theorem Near.locate (h : Near L x y ε) :
    |(alarm x ε:ℝ) - splitAt x y| ≤ slack L := by
  have hl := log_two_pos
  have hv := log_nonneg h.bound
  have ht := alarm_first x h.pos
  let a := alarm x ε
  let p := splitAt x y
  change |(a:ℝ)-p| ≤ 9 + log L/log 2
  rw [abs_le]
  constructor
  · rcases le_total a p with ha|ha
    · rw [neg_le,← sub_le_iff_le_add',le_div_iff₀ hl]
      linarith only [Echo.gain x ha,h.clock.1,(above h.pos).mp ht.1,hl]
    linarith only [div_nonneg hv hl.le,Nat.cast_le (α := ℝ) |>.mpr ha]
  by_cases he : a ≤ p+3
  · have hh : (a:ℝ) ≤ p+3 := by exact_mod_cast he
    linarith only [hh,div_nonneg hv hl.le]
  have hn := Echo.gain x (show p+3 ≤ a-1 by omega)
  have hy : time x (a-1) < m ε :=
    lt_of_not_ge (fun hu => ht.2 (a-1) (show a-1 < a by omega) ((above h.pos).mpr hu))
  rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat] at hn
  rw [← sub_le_iff_le_add',le_div_iff₀ hl]
  linarith only [hn,hy,h.clock.2]

theorem comparison {E : Set ℝ} {f : ℝ → ℝ} (h : Echo.Uniform E f) :
    ∃ L ≥ (1:ℝ), ∀ l ∈ E, ∀ ε > 0, l+ε ∈ E → Near L (f l) (f (l+ε)) ε := by
  obtain ⟨K,hK,ht⟩ := h.comparison
  have hl := one_le_exp_iff.mpr hK
  refine ⟨exp K,hl,fun l h₁ ε hp h₂ => ?_⟩
  have hu := ht l h₁ _ h₂
  rw [sub_add_cancel_left,abs_neg,abs_of_pos hp] at hu
  exact ⟨hl,h.regular.point _ (mem_image_of_mem _ h₁),
    h.regular.point _ (mem_image_of_mem _ h₂),hp,hu.1,hu.2⟩

end
end Tidal.Streak
