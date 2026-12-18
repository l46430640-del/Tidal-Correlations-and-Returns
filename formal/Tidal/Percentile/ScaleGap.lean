import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Tidal.Percentile.Order

open Set Real
namespace Tidal.Percentile
noncomputable section
open Letter Letter.Scan

/-! The two raw height scales coincide at two calibrated percentiles
equally far from s. Their half separation is at most log(2) s²/3. -/

private def step (s : ℝ) := exp (2*log 2*s/3)
private def mass (s : ℝ) := step s ^ 6

def crossing (s : ℝ) := (mass s+step s ^ 4)/(1+step s ^ 4)
def low (s : ℝ) := log (crossing s)/(2*log 2)
def loss (s : ℝ) := s-low s
def pivot (s : ℝ) := Cuts.era (crossing s)

variable {s : ℝ}

private theorem step_gt (hs : 0 < s) : 1 < step s := by
  have := log_pos one_lt_two
  exact one_lt_exp_iff.mpr (by positivity)

private theorem step_le (ht : s ≤ 1/2) : step s ^ 3 ≤ 2 := by
  rw [step,← exp_nat_mul,← Real.log_le_log_iff (exp_pos _) two_pos,log_exp,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left ht (log_pos one_lt_two).le]

theorem crossing_range (hs : 0 < s) : 1 < crossing s ∧ crossing s < step s ^ 3 := by
  have ha := step_gt hs
  have hn := one_pos.trans ha
  have h₀ := one_lt_pow₀ ha (by decide : 3 ≠ 0)
  have h₁ := one_lt_pow₀ ha (by decide : 6 ≠ 0)
  have h₂ := mul_pos (pow_pos hn 3) (mul_pos (sub_pos.mpr ha) (sub_pos.mpr h₀))
  rw [crossing,mass,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [h₁,h₂]

private theorem step_log (s : ℝ) : log (step s) = 2*log 2*s/3 := log_exp _

theorem low_range (hs : 0 < s) : 0 < low s ∧ low s < s := by
  obtain ⟨h₁,h₂⟩ := crossing_range hs
  have hd := mul_pos two_pos (log_pos one_lt_two)
  have he := log_lt_log (one_pos.trans h₁) h₂
  rw [log_pow,step_log,Nat.cast_ofNat] at he
  rw [low,div_lt_iff₀ hd]
  exact ⟨div_pos (log_pos h₁) hd,by linarith only [he]⟩

private theorem ratio (s : ℝ) :
    step s ^ 3 / crossing s = cosh (2*(2*log 2*s/3)) / cosh (2*log 2*s/3) := by
  simp only [cosh_eq,exp_neg,show ∀ x, exp (2*x) = exp x ^ 2 from
    fun x => by rw [two_mul,exp_add,sq]]
  have hn : 0 < step s := exp_pos _
  rw [crossing,mass]
  unfold step at *
  field_simp
  ring

theorem loss_range (hs : 0 < s) : 0 < loss s ∧ loss s ≤ log 2 * s^2 / 3 := by
  refine ⟨sub_pos.mpr (low_range hs).2,?_⟩
  let x := 2*log 2*s/3
  have hn := one_pos.trans (crossing_range hs).1
  have hp := one_pos.trans (step_gt hs)
  have he : step s ^ 3 / crossing s ≤ exp (x^2/2) ^ 3 := by
    rw [ratio]
    refine le_trans ?_ (pow_le_pow_left₀ (cosh_pos x).le (cosh_le_exp_half_sq x) 3)
    rw [div_le_iff₀ (cosh_pos x),cosh_two_mul]
    nlinarith only [sq_nonneg (cosh x ^ 2-1),cosh_sq_sub_sinh_sq x]
  have h := log_le_log (by positivity) he
  rw [log_div (by positivity) hn.ne',log_pow,step_log,log_pow,log_exp,Nat.cast_ofNat] at h
  rw [loss,low,sub_le_comm,le_div_iff₀ (mul_pos two_pos (log_pos one_lt_two))]
  unfold x at h
  linarith only [h]

private theorem match_level (hs : 0 < s) :
    -Cuts.passage (mass s/crossing s) = pivot s := by
  have hp := (crossing_range hs).1
  have hm := one_pos.trans hp
  have hn : 0 < step s := exp_pos _
  have he : mass s-crossing s = step s ^ 4 * (crossing s-1) := by
    rw [crossing]
    field_simp
    ring
  have hc : (mass s/crossing s-1)^3 =
      (mass s)^2*(crossing s-1)^3/(crossing s)^3 := by
    rw [div_sub_one hm.ne',div_pow,he,mul_pow,mass]
    ring
  rw [pivot,Cuts.era,Cuts.passage,hc]
  have hz : 0 < crossing s-1 := sub_pos.mpr hp
  have hu : 0 < mass s := pow_pos hn _
  field_simp

def edge (s : ℝ) : Cut → ℝ
  | .early => 2*s-low s
  | .late => low s

theorem edge_value (hs : 0 < s) (ht : s ≤ 1/2) (c : Cut) :
    ∃ x ∈ Ioo (0:ℝ) 1, Ranks.rank x = edge s c ∧ scale c x = pivot s := by
  obtain ⟨hp,hp'⟩ := crossing_range hs
  have hx := one_pos.trans hp
  have hq : 1 < √(crossing s) := by nlinarith [sq_sqrt hx.le,sqrt_nonneg (crossing s)]
  have ha := step_le ht
  have hu : √(crossing s) < 2 := (sqrt_lt' two_pos).mpr (by linarith)
  have hh := one_pos.trans hq
  cases c
  case late =>
    refine ⟨√(crossing s)-1,⟨by linarith,by linarith⟩,?_,?_⟩
    · rw [Ranks.rank,add_sub_cancel,edge,low,log_sqrt hx.le]
      ring
    rw [scale,Ranks.height,add_sub_cancel,sq_sqrt hx.le,pivot]
  have hk := one_pos.trans (step_gt hs)
  have hj : √(crossing s) < step s ^ 3 := by nlinarith [sq_sqrt hx.le]
  refine ⟨step s ^ 3/√(crossing s)-1,⟨sub_pos.mpr ((one_lt_div hh).mpr hj),
    sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hh).mpr (by linarith))⟩,?_,?_⟩
  · rw [Ranks.rank,add_sub_cancel,edge,low,log_div (by positivity) hh.ne',log_pow,step_log,
      Nat.cast_ofNat,log_sqrt hx.le]
    have := log_pos one_lt_two
    field_simp
  rw [scale,add_sub_cancel,Spectral.negative,div_pow,sq_sqrt hx.le,
    show (step s ^ 3)^2 = mass s by rw [mass]; ring]
  exact match_level hs

variable {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}

/-- Raw height without preserving the tag of the selected cut. -/
def raw (σ : ℝ → ℂ) (c : ℕ → Cut) (i : ℕ) := height σ (c i) i

theorem bridge (hs : 0 < s) (ht : s ≤ 1/2) (z : Readings g f) (c : ℕ → Cut) (i : ℕ) :
    pivot s ≤ raw (f.signal g) c i ↔ score (f.signal g) c i ≤ edge s (c i) := by
  obtain ⟨u,hu,hq,he⟩ := edge_value hs ht (c i)
  obtain ⟨ht,hh⟩ := scale_eq z (c i) i
  rw [raw,← hh,← he,← hq,score,log_rising.le_iff_le ht hu]
  exact ((falling _).le_iff_ge hu ht)

theorem bit_score (z : Readings g f) (c : ℕ → Cut) (i : ℕ) :
    score (f.signal g) c i < 1/2 ↔ b.word i = true := by
  let v := Deviation.median
  have hv := Ranks.median_inside
  have he : Ranks.rank v = 1/2 := by
    rw [Ranks.rank,show 1+v = √2 by unfold v Deviation.median; ring,log_sqrt (by norm_num)]
    have := (log_pos one_lt_two)
    field_simp
  obtain ⟨ht,hh⟩ := scale_eq z (c i) i
  rw [← he,score,log_rising.lt_iff_lt ht hv,← (falling (c i)).lt_iff_gt hv ht,hh,← z.symbol (c i) i]
  have hs := ((z.marked (b.on_clock (b.stamp_in (c i) i)) (c i)).mpr ⟨i,rfl⟩).2
  rw [height,sample,z.stamps]
  cases h : c i <;> rw [h] at hs
  · change (f.signal g _).re < -4 at hs
    have ha : scale .early v = 27 := by
      unfold v Deviation.median
      rw [scale,add_sub_cancel,Spectral.negative,sq_sqrt (by norm_num)]
      norm_num [Cuts.passage]
    rw [ha,abs_of_neg (by linarith),high,decide_eq_true_iff]
    exact by constructor <;> intro <;> linarith
  change 1 < (f.signal g _).re at hs
  rw [scale,Ranks.median_height,abs_of_pos (by linarith),high,decide_eq_true_iff]

end
end Tidal.Percentile
