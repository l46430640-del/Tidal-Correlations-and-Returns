import Tidal.Ranks.Patterns
import Tidal.Curvature.Pulse

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Invert the era reading at any height above one. The inverse
in phase coordinates is nonexpanding all the way to the cubic pole. -/

def height (x : ℝ) := Cuts.era ((1+x)^2)

variable {x y s : ℝ}

theorem slope_aux (hx : 0 < x) (h : x < y) (hy : y ≤ 3) :
    (y-x)/2 ≤ Cuts.era (1+x) - Cuts.era (1+y) := by
  have hp := hx.trans h
  have he (u : ℝ) (hu : 0 < u) :
      Cuts.era (1+u) = (27/4)*(1/u^3+1/u^2) := by
    unfold Cuts.era
    rw [add_sub_cancel_left]
    field_simp
  rw [he x hx,he y hp,← mul_sub]
  have ht := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le h.le 3)
  have hi : (2/27)*(y-x) ≤ 1/x^2-1/y^2 := by
    have hb : 1/27 ≤ 1/(x*y^2) :=
      one_div_le_one_div_of_le (by positivity) (by
        have := mul_le_mul (h.le.trans hy) (pow_le_pow_left₀ hp.le hy 2) (sq_nonneg _)
          (by norm_num : (0:ℝ) ≤ 3)
        linarith)
    have ha : 1/27 ≤ 1/(x^2*y) :=
      hb.trans (one_div_le_one_div_of_le (by positivity) (by
        linarith [mul_le_mul_of_nonneg_left h.le (mul_pos hx hp).le]))
    have hv : 1/x^2-1/y^2 = (1/(x^2*y)+1/(x*y^2))*(y-x) := by field_simp; ring
    rw [hv]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h.le)
  linarith

theorem slope (hx : 0 < x) (h : x < y) (hy : y ≤ 1) :
    y-x < height x-height y := by
  have h1 : 0 < (1+x)^2-1 := by nlinarith
  have h2 : (1+x)^2-1 < (1+y)^2-1 := by nlinarith
  have h3 : (1+y)^2-1 ≤ 3 := by nlinarith
  have he := slope_aux h1 h2 h3
  rw [add_sub_cancel,add_sub_cancel] at he
  unfold height
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+y by linarith)]

theorem decrease (hx : 0 < x) (h : x < y) (hy : y ≤ 1) : height y < height x := by
  linarith [slope hx h hy]

theorem higher (hx : x ∈ Ioo (0:ℝ) 1) : 1 < height x :=
  lt_of_eq_of_lt (show 1 = height 1 by norm_num [height,Cuts.era]) (decrease hx.1 hx.2 le_rfl)

theorem lipschitz (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    |x-y| ≤ |height x-height y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm (height x)]
    exact this hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with h|h
  · simp [h]
  rw [abs_of_neg (sub_neg.mpr h)]
  exact le_trans (by linarith [slope hx.1 h hy.2.le] : -(x-y) ≤ height x-height y) (le_abs_self _)

def decode := Function.invFunOn height (Ioo (0:ℝ) 1)

theorem decoded (hs : 1 < s) : decode s ∈ Ioo (0:ℝ) 1 ∧ height (decode s) = s := by
  apply Function.invFunOn_pos
  let f (x : ℝ) := 27*(1+x)^2-4*s*((1+x)^2-1)^3
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f 1 < 0 := by unfold f; linarith
  have h0 : 0 < f 0 := by unfold f; norm_num
  obtain ⟨x,⟨ha,hb⟩,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨h1.le,h0.le⟩)
  have hx := lt_of_le_of_ne ha (fun h => h0.ne (h.symm ▸ he.symm))
  have hy := lt_of_le_of_ne hb (fun h => h1.ne (h ▸ he))
  have hp : 0 < (1+x)^2-1 := by nlinarith
  refine ⟨x,⟨hx,hy⟩,?_⟩
  rw [height,Cuts.era,div_eq_iff (by positivity)]
  unfold f at he
  linarith

theorem inverse (hx : x ∈ Ioo (0:ℝ) 1) : decode (height x) = x := by
  obtain ⟨h,he⟩ := decoded (higher hx)
  have ht := lipschitz h hx
  rwa [he,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at ht

theorem above_iff (hx : x ∈ Ioo (0:ℝ) 1) (hs : 1 < s) :
    s < height x ↔ x < decode s := by
  obtain ⟨hd,he⟩ := decoded hs
  conv_lhs => rw [← he]
  constructor
  · intro hh
    rcases lt_trichotomy x (decode s) with h|h|h
    · exact h
    · exact False.elim (hh.ne (congrArg height h.symm))
    exact False.elim (hh.not_gt (decrease hd.1 h hx.2.le))
  exact fun h => decrease hx.1 h hd.2.le

theorem decode_zero : Tendsto decode atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,h1⟩ := exists_between (lt_min he zero_lt_one)
  have hh := lt_min_iff.mp h1
  filter_upwards [eventually_gt_atTop (height δ),eventually_gt_atTop 1] with s h h'
  obtain ⟨hx,ht⟩ := decoded h'
  rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
  exact ((above_iff hx (higher ⟨hd,hh.2⟩)).mp (h.trans_eq ht.symm)).trans
    (by rw [inverse ⟨hd,hh.2⟩]; exact hh.1)

def tail (s : ℝ) := rank (decode s)
def coefficient := (27/32:ℝ)^(1/3:ℝ) / log 2

theorem cubic : Tendsto (fun s => s*(decode s)^3) atTop (𝓝 (27/32:ℝ)) := by
  let f (x : ℝ) := 27*(1+x)^2/(4*(2+x)^3)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hv := hf.tendsto.comp decode_zero
  rw [show f 0 = 27/32 by norm_num [f]] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with s hs
  obtain ⟨⟨hp,_⟩,he⟩ := decoded hs
  conv_rhs => lhs; rw [← he]
  unfold height Cuts.era
  rw [show (1+decode s)^2-1 = decode s*(2+decode s) by ring]
  simp only [Function.comp_apply,f]
  field_simp

theorem logarithm : Tendsto (fun s => log (1+decode s)/decode s) atTop (𝓝 1) := by
  have hu := (decode_zero.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 1] with s hs
    have hp := (decoded hs).1.1
    rw [le_div_iff₀ hp]
    exact le_trans (by field_simp; linarith :
      (1+decode s)⁻¹ * decode s ≤ 1-(1+decode s)⁻¹) (one_sub_inv_le_log_of_pos (by positivity))
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hp := (decoded hs).1.1
  rw [div_le_iff₀ hp]
  linarith [log_le_sub_one_of_pos (show 0 < 1+decode s by positivity)]

theorem one_third :
    Tendsto (fun s : ℝ => s^(1/3:ℝ)*tail s) atTop (𝓝 coefficient) := by
  have he := ((cubic.rpow_const (p := 1/3) (by norm_num)).mul logarithm).div_const (log 2)
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hp := (decoded hs).1.1
  have hs' := zero_lt_one.trans hs
  change (s * decode s ^ 3) ^ (1/3:ℝ) * (log (1+decode s) / decode s) / log 2 = _
  rw [mul_rpow hs'.le (by positivity),← rpow_natCast_mul hp.le,
    show (↑(3:ℕ):ℝ)*(1/3:ℝ) = 1 by norm_num,rpow_one,tail,rank]
  field_simp

theorem two_thirds :
    Tendsto (fun s : ℝ => s^(2/3:ℝ)*(tail s)^2) atTop (𝓝 (coefficient^2)) := by
  apply (one_third.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [mul_pow,← rpow_mul_natCast hs.le]
  norm_num

def excursion (hs : 1 < s) : Pattern 1 where
  test v := s < height (v 0)
  region := Iio (decode s)
  meas := measurableSet_Iio
  exactOn _ hx := above_iff hx.1 hs
  localTest := by
    filter_upwards [point_gauss,fixed_threshold (decode s) (0 : Fin 1)] with x hx he
    have h0 : ∀ᶠ v in 𝓝 (series 1 x), v 0 ∈ Ioo (0:ℝ) 1 :=
      ((continuous_apply (0 : Fin 1)).tendsto (series 1 x)).eventually (Ioo_mem_nhds hx.1.1 hx.1.2)
    filter_upwards [h0,he] with v hv hu using
      (above_iff hv hs).trans (hu.1.trans (above_iff hx.1 hs).symm)

theorem excursion_prob (hs : 1 < s) : (excursion hs).prob = tail s :=
  above_prob (Ioo_subset_Icc_self (decoded hs).1)

theorem exact_ratio (hx : x ∈ Ioo (0:ℝ) 1) :
    -Cuts.passage ((1+x)^2) / height x = (1+x)^2 := by
  have he := (zero_lt_one.trans (higher hx)).ne'
  rw [div_eq_iff he,height,Cuts.passage,Cuts.era]
  ring

theorem median_height : height median = 27/2 := by
  rw [height,median,add_sub_cancel,sq_sqrt (by norm_num)]
  norm_num [Cuts.era]

theorem bit_test (hs : 1 < s) : 27/2 < s ↔ decode s < median := by
  have ht := above_iff (decoded hs).1 (by norm_num : (1:ℝ) < 27/2)
  rw [(decoded hs).2,← median_height,inverse median_inside,median_height] at ht
  exact ht

theorem decode_error (hs : 1 < s) (hx : x ∈ Ioo (0:ℝ) 1) :
    |decode s - x| ≤ |s - height x| := by
  simpa only [(decoded hs).2] using lipschitz (decoded hs).1 hx

theorem recovered (hs : 1 < s) : (2:ℝ)^rank (decode s) - 1 = decode s := by
  have hp := (decoded hs).1.1
  rw [rank,rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ log_two_pos.ne',
    exp_log (by positivity)]
  ring

theorem follows {e : ℕ → ℝ} (hx : Point x) (he : ∀ᶠ i in atTop, 1 < e i)
    (ht : Tendsto (fun i => e i-height (gaussMap^[i] x)) atTop (𝓝 0)) :
    Follows x (decode ∘ e) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [he,Metric.tendsto_nhds.mp ht δ hd] with i hi ht
  simp only [Real.dist_eq,sub_zero,Function.comp_apply] at ht ⊢
  exact (decode_error hi (hx.iter i).1).trans_lt ht

end
end Tidal.Ranks
