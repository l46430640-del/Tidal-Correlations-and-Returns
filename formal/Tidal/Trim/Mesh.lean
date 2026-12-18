import Tidal.Trim.Maxima

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! A single deterministic mesh avoids the final countable family of
geometric progressions. Both variance and double hits have the same
summable majorant, and successive sample sizes have ratio one in the limit. -/

def t (j : ℕ) := size j^(9/10:ℝ)
def w (j : ℕ) := size j^(3/5:ℝ)
def m (j : ℕ) := ⌈exp (t j)⌉₊
def capAt (j : ℕ) := ⌈(m j:ℝ)*w j⌉₊

theorem t_pos (j : ℕ) : 0 < t j := rpow_pos_of_pos (size_pos j) _
theorem w_one (j : ℕ) : 1 ≤ w j :=
  one_le_rpow (one_lt_two.le.trans (size_le _)) (by norm_num)
theorem t_le_log (j : ℕ) : t j ≤ log (m j) := by
  have he : exp (t j) ≤ m j := Nat.le_ceil _
  exact (exp_le_exp.mp (he.trans_eq (exp_log ((exp_pos _).trans_le he)).symm))

theorem m_one (j : ℕ) : 1 < m j := by
  have he : exp (t j) ≤ m j := Nat.le_ceil _
  exact_mod_cast (one_lt_exp_iff.mpr (t_pos j)).trans_le he

theorem m_pos (j : ℕ) : 0 < (m j:ℝ) := by exact_mod_cast (one_pos.trans (m_one j))

theorem size_mono : Monotone size := fun _ _ h => by unfold size; gcongr
theorem t_mono : Monotone t :=
  fun _ _ h => rpow_le_rpow (size_pos _).le (size_mono h) (by norm_num)
theorem m_mono : Monotone m :=
  fun _ _ h => Nat.ceil_mono (exp_le_exp.mpr (t_mono h))

theorem t_top : Tendsto t atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp size_top
theorem m_top : Tendsto m atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_exp_atTop.comp t_top)

theorem cap_bounds (j : ℕ) :
    (m j:ℝ)*w j ≤ capAt j ∧ (capAt j:ℝ)+1 ≤ (m j:ℝ)*(3*w j) := by
  have hp : 1 ≤ (m j:ℝ) := by exact_mod_cast (m_one j).le
  have hw := w_one j
  have h1 : (capAt j:ℝ) < (m j:ℝ)*w j+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  exact ⟨Nat.le_ceil _,by nlinarith⟩

theorem w_eq (j : ℕ) : w j^(3:ℕ) = t j^2 := by
  unfold w t
  rw [← rpow_mul_natCast (size_pos _).le,← rpow_mul_natCast (size_pos _).le]
  congr 1
  norm_num

theorem w_small : Tendsto (fun j => w j / t j) atTop (𝓝 0) := by
  have hl := ((tendsto_rpow_atTop (by norm_num : 0 < (3/10:ℝ))).comp size_top).inv_tendsto_atTop
  apply hl.congr
  intro j
  unfold w t
  rw [← rpow_sub (size_pos _),show (3/5:ℝ)-9/10 = -(3/10) by norm_num,rpow_neg (size_pos _).le]
  rfl

theorem w_thin : Summable (fun j => 1/w j^2) := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ)<6/5))
  simp only [Nat.cast_add,Nat.cast_ofNat] at hs
  convert! hs using 1
  funext j
  unfold w size
  rw [← rpow_two,← rpow_mul (by positivity : (0:ℝ)≤j+2)]
  norm_num

theorem m_thin : Summable (fun j => 1/(m j:ℝ)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (w_thin.mul_left 2)
  intro j
  have hm := m_pos j
  have hw := w_one j
  have h1 := pow_div_factorial_le_exp _ (t_pos j).le 2
  norm_num at h1
  have h2 : exp (t j) ≤ m j := Nat.le_ceil _
  rw [← w_eq] at h1
  have hp : 0 < w j := one_pos.trans_le hw
  field_simp
  nlinarith [pow_le_pow_right₀ hw (by decide : 2 ≤ 3)]

theorem cost_small : Tendsto (fun j => capAt j/normFactor (m j)) atTop (𝓝 0) := by
  have ht := w_small.const_mul 3
  rw [mul_zero] at ht
  apply squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (nLarge (m_one _)).le) _ ht
  intro j
  have hw := w_one j
  have hp := m_pos j
  calc
    _ ≤ ((m j:ℝ)*(3*w j))/(m j*t j) :=
      div_le_div₀ (by nlinarith [w_one j]) (by linarith [(cap_bounds j).2])
        (mul_pos hp (t_pos _)) (mul_le_mul_of_nonneg_left (t_le_log j) hp.le)
    _ = _ := by rw [mul_div_mul_left _ _ hp.ne',mul_div_assoc]

theorem log_bounds (j : ℕ) :
    log (m j) ≤ log ((capAt j:ℝ)+1) ∧
    log ((capAt j:ℝ)+1) ≤ log (m j)+3*w j := by
  have hw : 0 < w j := one_pos.trans_le (w_one _)
  have h1 := (le_mul_of_one_le_right (m_pos j).le (w_one j)).trans (cap_bounds j).1
  refine ⟨log_le_log (m_pos j) (by linarith),?_⟩
  have h2 := log_le_log (by positivity) (cap_bounds j).2
  rw [log_mul (m_pos j).ne' (by positivity)] at h2
  linarith [log_le_sub_one_of_pos (show 0 < 3*w j by positivity)]

theorem cap_log : Tendsto (fun j => log ((capAt j:ℝ)+1)/log (m j)) atTop (𝓝 1) := by
  have ht := (w_small.const_mul 3).const_add 1
  rw [mul_zero,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro j
    exact (one_le_div ((t_pos j).trans_le (t_le_log _))).mpr (log_bounds _).1
  intro j
  have hp := (t_pos j).trans_le (t_le_log _)
  refine (div_le_div_of_nonneg_right (log_bounds j).2 hp.le).trans ?_
  rw [add_div,div_self hp.ne',mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (one_pos.le.trans (w_one _)) (t_pos _) (t_le_log _)) (by norm_num))

theorem scheme : Scheme m capAt := by
  refine ⟨m_top,m_thin,cap_log,cost_small,?_,?_⟩
  · apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (w_thin.mul_left 3)
    intro j
    have hp := m_pos j
    have hw := one_pos.trans_le (w_one j)
    have ht := t_pos j
    calc
      _ ≤ ((m j:ℝ)*(m j*(3*w j)))/(m j*t j)^2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith [(cap_bounds j).2]) hp.le)
          (by positivity) (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (t_le_log _) hp.le) _)
      _ = _ := by rw [mul_pow,← w_eq]; field_simp
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (w_thin.mul_left 4)
  intro j
  have hp := m_pos j
  have hw := one_pos.trans_le (w_one j)
  calc
    _ ≤ (m j*(2/(m j*w j)))^2 := by
      have he : m j*w j ≤ capAt j+1 := by linarith [(cap_bounds j).1]
      gcongr
    _ = _ := by field_simp; ring

theorem step_zero : Tendsto (fun j => t (j+1)-t j) atTop (𝓝 0) := by
  have hu := (tendsto_rpow_atTop (by norm_num : 0 < (1/10:ℝ))).comp size_top
  apply squeeze_zero (fun j => sub_nonneg.mpr (t_mono (Nat.le_succ j))) _ (hu.const_div_atTop 1)
  intro j
  have he (j : ℕ) : t j = size j / size j^(1/10:ℝ) := by
    rw [t,show (9/10:ℝ) = 1-1/10 by norm_num,rpow_sub (size_pos _),rpow_one]
  rw [he,he]
  have hs := size_pos j
  have hp := size_pos (j+1)
  have hb := rpow_le_rpow hs.le (size_mono (Nat.le_succ j)) (by norm_num : (0:ℝ) ≤ 1/10)
  have hv := div_le_div_of_nonneg_left hp.le (by positivity) hb
  refine (sub_le_sub hv (le_refl _)).trans_eq ?_
  rw [← sub_div,size_succ,add_sub_cancel_left]
  rfl

theorem m_ratio : Tendsto (fun j => (m (j+1):ℝ)/m j) atTop (𝓝 1) := by
  have hm : Tendsto (fun j => (m j:ℝ)/exp (t j)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp (tendsto_exp_atTop.comp t_top)
  have ht := (hm.comp (tendsto_add_atTop_nat 1)).mul ((continuous_exp.tendsto _).comp step_zero) |>.div hm one_ne_zero
  rw [exp_zero,one_mul,div_one] at ht
  apply ht.congr
  intro j
  simp only [Function.comp_apply,Pi.div_apply,exp_sub]
  rw [div_mul_div_cancel₀ (exp_pos _).ne',div_div_div_cancel_right₀ (exp_pos _).ne']

theorem log_ratio : Tendsto (fun j => log (m (j+1))/log (m j)) atTop (𝓝 1) := by
  have ht := ((m_ratio.log one_ne_zero).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp m_top))).add_const 1
  rw [zero_add] at ht
  apply ht.congr
  intro j
  simp only [Function.comp_apply,log_div (m_pos _).ne' (m_pos _).ne',sub_div]
  rw [div_self ((t_pos j).trans_le (t_le_log _)).ne',sub_add_cancel]

theorem mesh_ratio : Tendsto (fun j => normFactor (m (j+1))/normFactor (m j)) atTop (𝓝 1) := by
  have ht := m_ratio.mul log_ratio
  rw [one_mul] at ht
  exact ht.congr fun _ => div_mul_div_comm ..

end
end Tidal.Trim
