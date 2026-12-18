import Tidal.Watch.Big

open Set Filter Topology Real
namespace Tidal.Budget
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open Watch (d Past)
open scoped ENNReal Classical

/-- Absorb a bounded endpoint correction into the cost. Digit two
then costs 5/2 instead of 3 in the first moment. -/
def height (x : ℝ) := if digit x 0 = 2 then (5:ℝ)/2 else d x

def potential (x : ℝ) := 2*log (2+x)

theorem corrected {x : ℝ} (hx : Point x) :
    cost x + (potential x-potential (gaussMap x)) ≤ 2*log (height x) := by
  have hp := hx.1.1
  have hy : gaussMap x ∈ Ioo (0:ℝ) 1 := (hx.iter 1).1
  have he : 1/x = (digit x 0:ℝ)+gaussMap x := hx.reciprocal 0
  have he' : (2+x)/x = 2*((digit x 0:ℝ)+gaussMap x)+1 := by
    rw [← he]
    field_simp
  have hh : (2+x)/x ≤ height x*(2+gaussMap x) := by
    rw [he',height]
    split
    next hd => rw [hd,Nat.cast_ofNat]; linarith only [hy.1]
    unfold d
    linarith only [hy.2,mul_nonneg (Nat.cast_nonneg (digit x 0)) hy.1.le]
  have hd : 0 < height x := by unfold height d; split <;> positivity
  have hg := hy.1
  have h := log_le_log (by positivity) hh
  rw [log_div (by positivity) hp.ne',log_mul hd.ne' (by positivity)] at h
  unfold potential cost
  linarith only [h]

theorem ends_cost {x y : ℝ} (hx : Point x) (hy : Point y) :
    potential y-potential x ≤ 1 := by
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
  rw [log_div (by norm_num) two_ne_zero] at he
  have hp := hy.1.1
  unfold potential
  linarith only [he,log_le_log (show 0 < 2+y by positivity) (show 2+y ≤ 3 by linarith [hy.1.2]),
    log_le_log two_pos (show 2 ≤ 2+x by linarith [hx.1.1])]

/-- Twos are free. No fixed digit costs more than a constant,
even as the exponential moment approaches the critical value. -/
def fee (B x : ℝ) := if digit x 0 = 2 then 0 else min B (log (48*d x))

def charge (s B x : ℝ) := 2*s*log (height x) - fee B x

variable {s B x : ℝ}

theorem charge_meas (s B : ℝ) : Measurable (charge s B) :=
  (measurable_const.mul (Measurable.ite
    (measurableSet_eq_fun (mdigit 0) measurable_const) measurable_const Watch.md).log).sub (Measurable.ite
    (measurableSet_eq_fun (mdigit 0) measurable_const) measurable_const
    (measurable_const.min (measurable_const.mul Watch.md).log))

theorem charge_past (s B : ℝ) : Past 1 (charge s B) := by
  intro x y hx hy he
  have h : digit x 0 = digit y 0 := by
    rw [← hx.nat_digit,← hy.nat_digit,he 0 (by decide)]
  simp only [charge,height,d,fee,h]

theorem fee_range (hB : 0 < B) (x : ℝ) : fee B x ∈ Icc 0 B := by
  have hp := log_nonneg (show 1 ≤ 48*d x by linarith [Watch.d_pos x])
  unfold fee
  split
  · exact ⟨le_rfl,hB.le⟩
  exact ⟨le_min hB.le hp,min_le_left ..⟩

theorem fee_bounded (B : ℝ) {M : ℕ} (hx : digit x 0 < M) :
    fee B x ≤ log (48*(M:ℝ)) := by
  have hh : d x ≤ M := by
    unfold d
    exact_mod_cast hx
  have hp : 1 ≤ 48*d x := by linarith [Watch.d_pos x]
  have ht : 48*d x ≤ 48*(M:ℝ) := by linarith
  unfold fee
  split
  · exact log_nonneg (hp.trans ht)
  exact (min_le_right ..).trans (log_le_log (one_pos.trans_le hp) ht)

private def two := Icc (1/3:ℝ) (1/2)

private theorem in_two (hx : Point x) (hd : digit x 0 = 2) : x ∈ two := by
  have h : 1/x = 2+gaussMap^[1] x := by
    simpa [hd] using hx.reciprocal 0
  have hv := (hx.iter 1).1
  have ha : 2 ≤ 1/x := by linarith [hv.1]
  have hb : 1/x ≤ 3 := by linarith [hv.2]
  rw [le_div_iff₀ hx.1.1] at ha
  rw [div_le_iff₀ hx.1.1] at hb
  exact ⟨by linarith,by linarith⟩

private theorem mass : phase.real two = 1/6 := by
  have hu : two ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨(by norm_num : (0:ℝ)<1/3).trans_le h.1,h.2.trans_lt (by norm_num)⟩
  rw [Measure.real,phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr hu,
    two,volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private def envelope (s x : ℝ) := (2:ℝ)^(2*s)*x^(-(2*s))

private theorem majorant (hs : 0 < s) (hx : Point x) :
    exp (2*s*log (d x)) ≤ envelope s x := by
  have hp := hx.1.1
  have hd : d x ≤ 2/x := by
    have hl : (digit x 0:ℝ) ≤ 1/x := Nat.floor_le (by change 0 ≤ 1/x; positivity)
    rw [d,le_div_iff₀ hp]
    linarith only [hx.1.2,(le_div_iff₀ hp).mp hl]
  rw [envelope,rpow_neg hp.le,← div_eq_mul_inv,← div_rpow two_pos.le hp.le,
    mul_comm,← rpow_def_of_pos (one_pos.trans_le (Watch.d_pos _))]
  exact rpow_le_rpow (zero_le_one.trans (Watch.d_pos _)) hd (by positivity)

/-- Distance from the critical moment one half, indexed by a scale t. -/
def tilt (t : ℝ) := (1-1/t)/2

theorem tilt_bounds {t : ℝ} (ht : 4 ≤ t) : 1/4 ≤ tilt t ∧ 2*tilt t < 1 := by
  have hp : 0 < t := by linarith
  unfold tilt
  constructor <;> linarith only [one_div_pos.mpr hp,
    one_div_le_one_div_of_le (by norm_num) ht]

private theorem rest {t : ℝ} (ht : 4 ≤ t) :
    (∫ x, envelope (tilt t) x ∂phase) ≤ 2*t := by
  have hp : 0 < t := by linarith
  have hi : -1 < -(2*tilt t) := by linarith only [(tilt_bounds ht).2]
  have hq : -(2*tilt t)+1 = 1/t := by unfold tilt; ring
  simp only [envelope,phase]
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hi),
    hq,one_rpow,zero_rpow (one_div_pos.mpr hp).ne',sub_zero,one_div_one_div]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two
    (tilt_bounds ht).2.le) hp.le

/-- Uniform contraction after distortion, all the way up to the
critical moment. -/
theorem discount {t : ℝ} (ht : 4 ≤ t) :
    2*(∫⁻ x, ENNReal.ofReal (exp (charge (tilt t) (log (48*t)) x)) ∂phase) ≤
      ENNReal.ofReal (23/24) := by
  let s := tilt t
  let B := log (48*t)
  have hp : 0 < t := by linarith
  have hs : 0 < s := by linarith only [(tilt_bounds ht).1]
  have hi : Integrable (envelope s) phase :=
    Integrable.const_mul ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
      (show (-1:ℝ) < -(2*s) by linarith only [(tilt_bounds ht).2])) _
  let u := exp (2*s*log (5/2))
  let f := two.indicator fun _ => u
  have hm : MeasurableSet two := measurableSet_Icc
  have hf : Integrable f phase := (integrable_const u).indicator hm
  have hf' : (∫ x, f x ∂phase) = 1/6*u := by
    unfold f
    rw [integral_indicator hm,setIntegral_const,mass,smul_eq_mul]
  have hm' := (charge_meas s B).exp
  have hh : ∀ᵐ x ∂phase, ‖exp (charge s B x)‖ ≤ f x + exp (-B)*envelope s x + 1/48 := by
    filter_upwards [point_ae] with x hx
    have hmaj := majorant hs hx
    have hp := (exp_pos _).le.trans hmaj
    have hz : 0 ≤ f x := indicator_nonneg (fun _ _ => (exp_pos _).le) _
    rw [Real.norm_of_nonneg (exp_pos _).le,charge,fee,height]
    split
    next h =>
      rw [sub_zero,show f x = u from indicator_of_mem (in_two hx h) _]
      exact (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hp)).trans
        (le_add_of_nonneg_right (by norm_num))
    rcases min_choice B (log (48*d x)) with h|h
    · rw [h,sub_eq_add_neg,add_comm,exp_add]
      exact (le_add_of_nonneg_of_le hz (mul_le_mul_of_nonneg_left hmaj (exp_pos _).le)).trans
        (le_add_of_nonneg_right (by norm_num))
    have hd := one_pos.trans_le (Watch.d_pos x)
    rw [h,exp_sub,exp_log (by positivity)]
    have hu := exp_le_exp.mpr (mul_le_of_le_one_left (log_nonneg (Watch.d_pos x))
      (show 2*s ≤ 1 from (tilt_bounds ht).2.le))
    rw [exp_log hd] at hu
    refine le_trans (b := 1/48) ((div_le_iff₀ (by positivity)).mpr (by linarith only [hu])) ?_
    exact le_add_of_nonneg_left (add_nonneg hz (mul_nonneg (exp_pos _).le hp))
  have hi' : Integrable (fun x => f x + exp (-B)*envelope s x) phase := hf.add (hi.const_mul (exp (-B)))
  have hg := hi'.add (integrable_const (1/48:ℝ))
  have hg' := hg.mono' hm'.aestronglyMeasurable hh
  have h₁ := integral_mono_ae hg' hg (show ∀ᵐ x ∂phase,
      exp (charge s B x) ≤ f x + exp (-B)*envelope s x + 1/48 from
    hh.mono fun _ h => le_trans (le_abs_self _) h)
  simp only [Pi.add_apply] at h₁
  rw [integral_add hi' (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add hf (hi.const_mul _),hf',integral_const_mul] at h₁
  rw [← ofReal_integral_eq_lintegral_ofReal hg' (.of_forall fun _ => (exp_pos _).le),
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left h₁ two_pos.le).trans ?_
  have hc : exp (-B)*(∫ x, envelope s x ∂phase) ≤ 1/24 := by
    refine (mul_le_mul_of_nonneg_left (rest ht) (exp_pos _).le).trans ?_
    rw [exp_neg,show B = log (48*t) by rfl,exp_log (by positivity)]
    field_simp
    norm_num
  have hu : u ≤ 5/2 := by
    rw [show u = (5/2:ℝ)^(2*s) by rw [rpow_def_of_pos (by norm_num)]; unfold u; rw [mul_comm]]
    exact rpow_le_self_of_one_le (by norm_num) (tilt_bounds ht).2.le
  linarith only [hc,hu]

end
end Tidal.Budget
