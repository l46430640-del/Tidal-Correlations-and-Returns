import Tidal.Deviation.Labels

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! A margin in tail coordinates gives an explicit two-sided
perturbation interval, independent of the orientation of the branch. -/

variable {x y a b r : ℝ} {k : ℕ}

def branch (x : ℝ) (k : ℕ) := gaussWord (digitPrefix (digits x) k)

theorem continuous_branch (x : ℝ) (k : ℕ) (ha : 0 ≤ a) :
    ContinuousOn (branch x k) (Icc a b) :=
  fun _ ht => (hasDerivAt_gaussWord_prefix (digits x) k (ha.trans ht.1)).continuousAt.continuousWithinAt

theorem secant (x : ℝ) (k : ℕ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    len x k / 2 * (b-a) ≤ (-1:ℝ)^k * (branch x k b - branch x k a) := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (branch x k) hab (continuous_branch x k ha)
    (fun _ ht => (hasDerivAt_gaussWord_prefix _ _ (ha.trans ht.1.le)).differentiableAt.differentiableWithinAt)
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩
  have hl := (gaussPrefix_density_bounds (digits x) k hc').1
  have h : (-1:ℝ)^k * deriv (branch x k) c = |deriv (branch x k) c| := by
    unfold branch
    rw [abs_deriv_gaussWord_prefix _ _ hc'.1,(hasDerivAt_gaussWord_prefix _ _ hc'.1).deriv,
      ← mul_div_assoc,← mul_pow]
    simp
  rw [he,← mul_div_assoc] at h
  apply (le_div_iff₀ (sub_pos.mpr hab)).mp
  rw [h,← he,div_eq_mul_one_div,mul_comm]
  exact hl

theorem local_inverse (hx : Point x) (hr : 0 < r) (h₀ : r ≤ gaussMap^[k] x)
    (h₁ : gaussMap^[k] x ≤ 1-r) (hy : |x-y| < len x k/2*r) :
    ∃ t ∈ Ioo (gaussMap^[k] x-r) (gaussMap^[k] x+r), branch x k t = y := by
  let u := gaussMap^[k] x
  have ha : 0 ≤ u-r := sub_nonneg.mpr h₀
  have hb : u+r ≤ 1 := le_sub_iff_add_le.mp h₁
  have hL := secant x k ha (hx.iter k).1.2.le (sub_lt_self u hr)
  have hR := secant x k (hx.iter k).1.1.le hb (lt_add_of_pos_right u hr)
  rw [sub_sub_cancel,show branch x k u = x from hx.prefix k] at hL
  rw [add_sub_cancel_left,show branch x k u = x from hx.prefix k] at hR
  have hd := abs_lt.mp hy
  have hab : u-r ≤ u+r := by linarith
  rcases neg_one_pow_eq_or ℝ k with h|h <;> rw [h] at hL hR
  · exact intermediate_value_Ioo hab (continuous_branch x k ha) (show y ∈ _ from ⟨by linarith,by linarith⟩)
  exact intermediate_value_Ioo' hab (continuous_branch x k ha) (show y ∈ _ from ⟨by linarith,by linarith⟩)

def Margin (x : ℝ) (k : ℕ) (r : ℝ) :=
  r ≤ gaussMap^[k] x ∧ gaussMap^[k] x ≤ 1-r ∧ r ≤ |gaussMap^[k] x-median|

theorem Margin.stable (hm : Margin x k r) (hx : Point x) (hy : Point y) (hr : 0 < r)
    (hd : |x-y| < len x k/2*r) :
    Agree k x y ∧ bit (gaussMap^[k] x) = bit (gaussMap^[k] y) := by
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := local_inverse hx hr hm.1 hm.2.1 hd
  have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hm.1],by linarith [hm.2.1]⟩
  have he := cancel_word (word x k).val (word x k).property.2 ht0
  rw [(word x k).property.1] at he
  refine ⟨same_word.mpr (hy.eq_word ⟨t,ht0,rfl⟩).symm,?_⟩
  change gaussMap^[k] (branch x k t) = t at he
  rw [he]
  have hb : gaussMap^[k] x < median ↔ t < median := by
    rcases le_abs.mp hm.2.2 with h|h <;> constructor <;> intro <;> linarith
  simp only [bit,hb]

def size (k : ℕ) : ℝ := k + 2
theorem size_le (k : ℕ) : 2 ≤ size k := by unfold size; simp
theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
theorem size_succ (k : ℕ) : size (k+1) = size k+1 := by unfold size; push_cast; ring
theorem size_top : Tendsto size atTop atTop :=
  tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop

theorem inverse_powers {p : ℕ} (hp : 1 < p) : Summable fun k => 1/size k^p := by
  simpa only [Nat.cast_add,Nat.cast_ofNat,size] using
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr hp)

theorem avoid (a : ℝ) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ k in atTop, 1/size k^2 ≤ |gaussMap^[k] x-a| := by
  let U := fun k => Ioo (a-1/size k^2) (a+1/size k^2)
  have he (n : ℕ) : gaussMeasure (gaussMap^[n] ⁻¹' U n) ≤ ENNReal.ofReal (4*(1/size n^2)) := by
    rw [(measurePreserving_gaussMap.iterate _).measure_preimage measurableSet_Ioo.nullMeasurableSet]
    refine (equivalent.2 _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul]
    refine (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans ?_
    rw [Real.volume_Ioo,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (congrArg _ (by ring))
  filter_upwards [bc ((inverse_powers (p := 2) (by decide)).mul_left 4)
    (Eventually.of_forall he)] with x hx
  filter_upwards [hx] with n hn
  exact le_of_not_gt fun ha => hn ⟨by linarith [(abs_lt.mp ha).1],by linarith [(abs_lt.mp ha).2]⟩

theorem avoid_prefix (a : ℝ) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ k in atTop, ∀ j ≤ k, 1/size k^2 ≤ |gaussMap^[j] x-a| := by
  filter_upwards [avoid a,ae_all_iff.mpr fun j =>
    (measurePreserving_gaussMap.iterate j).quasiMeasurePreserving.ae (off a)] with x hx hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  have ht : Tendsto (fun k => 1/size k^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp size_top).const_div_atTop 1
  filter_upwards [(eventually_all_finite (finite_Iio N)).mpr fun j _ =>
    ht.eventually_le_const (abs_pos.mpr (sub_ne_zero.mpr (hy j)))] with k hk j hj
  rcases lt_or_ge j N with h|h
  · exact hk j h
  refine le_trans ?_ (hN _ h)
  have hp := size_pos j
  apply one_div_le_one_div_of_le (by positivity)
  unfold size
  gcongr

theorem margin_ae : ∀ᵐ x ∂phase, ∀ᶠ k in atTop, ∀ j ≤ k, Margin x j (1/size k^2) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [avoid_prefix 0,avoid_prefix 1,avoid_prefix median,ae_gaussMeasure_mem_unit,
    ae_gaussMeasure_irrational] with x h0 h1 hm hu hi
  filter_upwards [h0,h1,hm] with k hk0 hk1 hkm j hj
  have ht := (Point.iter ⟨hu,hi⟩ j).1
  have ha := hk0 j hj
  have hb := hk1 j hj
  rw [sub_zero,abs_of_pos ht.1] at ha
  rw [abs_of_neg (sub_neg.mpr ht.2)] at hb
  exact ⟨ha,by linarith,hkm j hj⟩

end
end Tidal.Crossover
