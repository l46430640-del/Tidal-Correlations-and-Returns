import Tidal.Trim.Capped

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! The same orthogonality estimate handles fixed and growing caps.
We shall need both only on the chosen subsequence. -/

def noise (n B : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, residual i B x
def clipped (x : ℝ) (n B : ℕ) := ∑ i ∈ Finset.range n, cap i B x
def coefficient (x : ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, (1+back x i))/n

theorem noise_past (n B : ℕ) : Past n (noise n B) := by
  intro x y hx hy h
  unfold noise
  exact Finset.sum_congr rfl fun i hi => (residual_past _ _).mono
    (Finset.mem_range.mp hi) x y hx hy h

theorem noise_int (n B : ℕ) : Integrable (noise n B) phase :=
  integrable_finsetSum _ fun i _ => residual_int i B

theorem variance (n B : ℕ) :
    Integrable (fun x => noise n B x ^ 2) phase ∧ ∫ x, noise n B x^2 ∂phase ≤ 4*n*B := by
  induction n with
  | zero => simp [noise]
  | succ n ih =>
    have hp := residual_mul (noise_int n B) n B
    have hi : Integrable (fun x => residual n B x^2) phase := by
      simp_rw [sq]
      exact residual_mul (residual_int ..) _ _
    have h0 := ortho (noise_past n B) (noise_int n B) B
    have he : (fun x => noise (n+1) B x^2) = fun x => noise n B x^2 +
        residual n B x^2 + 2*(noise n B x*residual n B x) := by
      funext x
      rw [noise,Finset.sum_range_succ,noise]
      ring
    simp only [he]
    refine ⟨(ih.1.add hi).add (hp.const_mul 2),?_⟩
    rw [integral_add (f := fun x => noise n B x^2+residual n B x^2) (ih.1.add hi) (hp.const_mul 2),integral_add ih.1 hi,integral_const_mul,
      h0,Nat.cast_succ]
    linarith only [ih.2, residual_sq n B]

theorem noise_tail (n B : ℕ) {r : ℝ} (hr : 0 < r) :
    phase {x | r ≤ |noise n B x|} ≤ ENNReal.ofReal (4*n*B/r^2) := by
  obtain ⟨hi,h⟩ := variance n B
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => sq_nonneg
    (noise n B x)) hi (r^2)
  rw [← ENNReal.ofReal_toReal (measure_ne_top phase _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top phase _))
    (sq_nonneg r)).trans (ht.trans h)
  intro x hx
  exact (pow_le_pow_left₀ hr.le hx 2).trans_eq (sq_abs _)

theorem clipped_error (x : ℝ) (n B : ℕ) :
    |clipped x n B - noise n B x - (∑ i ∈ Finset.range n, (1+back x i))*log ((B:ℝ)+1)| ≤ 2*n := by
  unfold clipped noise residual
  rw [Finset.sum_sub_distrib,sub_sub_cancel,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => estimate_error i B x)).trans_eq (by simp [mul_comm]))

theorem noise_vanish {m B : ℕ → ℕ} {r u : ℕ → ℝ} (hs : Summable u)
    (hr : ∀ᶠ j in atTop, 0 < r j) (hb : ∀ᶠ j in atTop, m j*(B j:ℝ)/(r j)^2 ≤ u j) :
    ∀ᵐ x ∂phase, Tendsto (fun j => noise (m j) (B j) x/r j) atTop (𝓝 0) := by
  have h (k : ℕ) : ∀ᵐ x ∂phase, ∀ᶠ j in atTop, |noise (m j) (B j) x| < tol k * r j := by
    let E := fun j => {x | tol k*r j ≤ |noise (m j) (B j) x|}
    have hp := tol_pos k
    have he : ∀ᶠ j in atTop, phase (E j) ≤ ENNReal.ofReal ((4/tol k^2)*u j) := by
      filter_upwards [hr,hb] with j hj hj'
      refine (noise_tail _ _ (mul_pos hp hj)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 4*m j*B j/(tol k*r j)^2 = (4/tol k^2)*(m j*(B j:ℝ)/(r j)^2) by field_simp]
      exact mul_le_mul_of_nonneg_left hj' (by positivity)
    filter_upwards [bc (hs.mul_left _) he] with x hx
    exact hx.mono fun _ h' => lt_of_not_ge h'
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd).exists
  filter_upwards [hx k,hr] with j hj hp
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact hj.trans (mul_lt_mul_of_pos_right hk hp)

def density := 1/log 2

theorem density_pos : 0 < density := one_div_pos.mpr log_two_pos

theorem clipped_limit (B : ℕ) : ∀ᵐ x ∂phase,
    Tendsto (fun n => clipped x n B/n) atTop (𝓝 (log ((B:ℝ)+1)*density)) := by
  have he := pointwise _ _ inferInstance _ ergodic_gaussMap _
    (integrable_gaussTruncatedDigit B)
  rw [integral_gaussTruncatedDigit] at he
  filter_upwards [volume_restrict_absolutelyContinuous_gaussMeasure.ae_le he] with x hx
  rw [density,mul_one_div]
  apply hx.congr
  intro n
  rw [birkhoffAverage,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem averaged (x : ℝ) (n B : ℕ) (hn : 0 < n) :
    |clipped x n B/n-noise n B x/n-coefficient x n*log ((B:ℝ)+1)| ≤ 2 := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [coefficient,div_mul_eq_mul_div,← sub_div,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact clipped_error ..

theorem coefficient_along {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hs : Summable (fun j => 1/(m j:ℝ))) :
    ∀ᵐ x ∂phase, Tendsto (fun j => coefficient x (m j)) atTop (𝓝 density) := by
  have hp := hm.eventually (eventually_gt_atTop 0)
  have he (B : ℕ) : ∀ᵐ x ∂phase,
      Tendsto (fun j => noise (m j) B x/m j) atTop (𝓝 0) := by
    refine noise_vanish (m := m) (B := fun _ => B) (r := fun j => m j)
      (hs.mul_right (B:ℝ)) (hp.mono fun _ h => Nat.cast_pos.mpr h) ?_
    filter_upwards [hp] with j hj
    field_simp
    exact le_rfl
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr clipped_limit] with x hx hB
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hl : Tendsto (fun B : ℕ => δ * log ((B:ℝ)+1)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).const_mul_atTop hd
  obtain ⟨B,hb⟩ := (hl.eventually (eventually_gt_atTop 3)).exists
  have hl0 : 0 < log ((B:ℝ)+1) := pos_of_mul_pos_right (by linarith : 0 < δ*log ((B:ℝ)+1)) hd.le
  have ht := ((hB B).comp hm).sub (hx B)
  rw [sub_zero] at ht
  filter_upwards [hp,Metric.tendsto_nhds.mp ht 1 one_pos] with j hj ha
  simp only [Real.dist_eq,Function.comp_apply,abs_lt] at ha ⊢
  obtain ⟨hl',hr⟩ := abs_le.mp (averaged x _ B hj)
  constructor <;> apply (mul_lt_mul_iff_left₀ hl0).mp <;> linarith

def normFactor (n : ℕ) := (n:ℝ)*log n

theorem nLarge {n : ℕ} (hn : 1 < n) : 0 < normFactor n :=
  mul_pos (by positivity) (log_pos (by exact_mod_cast hn))

theorem varying {m B : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hs : Summable (fun j => 1/(m j:ℝ)))
    (hl : Tendsto (fun j => log ((B j:ℝ)+1)/log (m j)) atTop (𝓝 1))
    (hn : ∀ᵐ x ∂phase, Tendsto (fun j => noise (m j) (B j) x/normFactor (m j)) atTop (𝓝 0)) :
    ∀ᵐ x ∂phase, Tendsto (fun j => clipped x (m j) (B j)/normFactor (m j)) atTop (𝓝 density) := by
  filter_upwards [coefficient_along hm hs,hn] with x hc hx
  have ha := hx.add (hc.mul hl)
  rw [mul_one,zero_add] at ha
  have hv := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)).const_div_atTop 2
  have h1 := ha.sub hv
  have h2 := ha.add hv
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have he (n b : ℕ) (hn : 1 < n) :
      |clipped x n b/normFactor n - (noise n b x/normFactor n +
        coefficient x n*(log ((b:ℝ)+1)/log n))| ≤ 2/log n := by
    have hp := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    rw [normFactor,← div_div,← div_div (noise n b x),← mul_div_assoc,← add_div,
      ← sub_div,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,← sub_sub]
    exact averaged x n b (by omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 <;>
    filter_upwards [hm.eventually (eventually_gt_atTop 1)] with j hj <;>
    simp only [Function.comp_apply] <;>
    linarith [(abs_le.mp (he _ (B j) hj)).1,(abs_le.mp (he _ (B j) hj)).2]

end
end Tidal.Trim
