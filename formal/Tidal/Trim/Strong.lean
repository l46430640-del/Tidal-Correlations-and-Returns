import Tidal.Trim.Mesh

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! Interpolate the trimmed sum and the smaller peak on exactly the
same mesh. No regularity is imposed on the locations of the maxima. -/

theorem factor_mono : Monotone normFactor := by
  intro n k hn
  rcases n.eq_zero_or_pos with he|he
  · subst n
    rcases k.eq_zero_or_pos with h|h
    · subst k; rfl
    simp only [normFactor,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast h))
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast he
  exact mul_le_mul (Nat.cast_le.mpr hn)
    (log_le_log (by positivity) (Nat.cast_le.mpr hn)) (log_nonneg hp) (Nat.cast_nonneg _)

theorem factor_top : Tendsto normFactor atTop atTop :=
  tendsto_atTop_mono' _ (f₁ := fun n : ℕ => (n:ℝ)) (by
    filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hn
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hn) tendsto_natCast_atTop_atTop

theorem between (N n : ℕ) (h : m N ≤ n) : ∃ j ≥ N, m j ≤ n ∧ n < m (j+1) := by
  have he : ∃ j, n < m (j+1) :=
    ((m_top.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop n)).exists
  have ht := Nat.find_spec he
  have hj : N ≤ Nat.find he := le_of_not_gt fun hn => ht.not_ge ((m_mono hn).trans h)
  refine ⟨_,hj,?_,ht⟩
  rcases (Nat.find he).eq_zero_or_pos with hz|hz
  · exact (m_mono (hz.le.trans (Nat.zero_le _))).trans h
  have hl := Nat.find_min he (Nat.sub_lt hz (by decide : 0 < 1))
  exact le_of_not_gt (by rwa [Nat.sub_add_cancel hz] at hl)

theorem interpolate {F : ℕ → ℝ} {a : ℝ} (hF : Monotone F) (hp : ∀ n, 0 ≤ F n)
    (ht : Tendsto (fun j => F (m j)/normFactor (m j)) atTop (𝓝 a)) :
    Tendsto (fun n => F n/normFactor n) atTop (𝓝 a) := by
  have hl := ht.div mesh_ratio one_ne_zero
  have hu := (ht.comp (tendsto_add_atTop_nat 1)).mul mesh_ratio
  rw [div_one] at hl
  rw [mul_one] at hu
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_const_lt hb)
    filter_upwards [eventually_ge_atTop (m N)] with n hn
    obtain ⟨j,hj,ha,hb⟩ := between N n hn
    have he := hN j hj
    rw [Pi.div_apply,div_div_div_cancel_right₀ (nLarge (m_one j)).ne'] at he
    exact he.trans_le (div_le_div₀ (hp _) (hF ha) (nLarge ((m_one j).trans_le ha))
      (factor_mono hb.le))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually_lt_const hb)
  filter_upwards [eventually_ge_atTop (m N)] with n hn
  obtain ⟨j,hj,ha,hb⟩ := between N n hn
  have he := hN j hj
  simp only [Function.comp_apply,div_mul_div_cancel₀ (nLarge (m_one (j+1))).ne'] at he
  exact lt_of_le_of_lt (div_le_div₀ (hp _) (hF hb.le) (nLarge (m_one j)) (factor_mono ha)) he

theorem rest_nonneg (x : ℝ) (n : ℕ) : 0 ≤ rest x n :=
  (show 0 = rest x 0 by simp [rest,peak,raw]).le.trans (rest_mono x (Nat.zero_le _))

theorem trimmed : ∀ᵐ x ∂phase, Tendsto (fun n => rest x n/normFactor n) atTop (𝓝 density) := by
  filter_upwards [scheme.trimmed] with x hx
  exact interpolate (rest_mono x) (rest_nonneg _) hx

theorem smaller_zero : ∀ᵐ p ∂area,
    Tendsto (fun n => smaller p n/normFactor n) atTop (𝓝 0) := by
  filter_upwards [scheme.pair] with p hp
  exact interpolate (smaller_mono p) (by intro; unfold smaller; positivity) hp

def least (p : Pair) (n : ℕ) := min (raw p.1 n) (raw p.2 n)

theorem least_law : ∀ᵐ p ∂area, Tendsto (fun n => least p n/normFactor n) atTop (𝓝 density) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae trimmed,
    Measure.quasiMeasurePreserving_snd.ae trimmed,smaller_zero] with p hx hy hs
  have hl := hx.min hy
  have hu := (hx.max hy).add hs
  rw [min_self] at hl
  rw [max_self,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hp := nLarge hn
    rw [min_div_div_right hp.le]
    unfold least rest
    exact div_le_div_of_nonneg_right (min_le_min (sub_le_self _ (by positivity))
      (sub_le_self _ (by positivity))) hp.le
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := nLarge hn
  rw [max_div_div_right hp.le,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold least smaller rest
  rw [add_min]
  have hl := le_max_left (raw p.1 n-(peak p.1 n:ℝ)) (raw p.2 n-(peak p.2 n:ℝ))
  have hr := le_max_right (raw p.1 n-(peak p.1 n:ℝ)) (raw p.2 n-(peak p.2 n:ℝ))
  exact le_min ((min_le_left ..).trans (by linarith)) ((min_le_right ..).trans (by linarith))

end
end Tidal.Trim
