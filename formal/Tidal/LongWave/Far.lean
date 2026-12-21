import Tidal.LongWave.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

/-- A full-dimensional open window, translated arbitrarily far in
logarithmic area. Its volume and thickness do not change. -/
theorem far (ha : 0 < a) (hc : 1 ≤ C) (hd : 0 < δ) (T : ℝ)
    (hK : MeasurableSet K) (hv : 0 < volume K)
    (hh : ∀ x ∈ K, x 0 ∈ Ico 0 a ∧ 2*a ≤ x 2 ∧ a ≤ State.n x ∧ State.h x ≤ C) :
    ∃ x ∈ K, ∃ u ≥ T, 0 ≤ u ∧ Ready δ (slide u x) := by
  let L := max 1 (16/δ)
  have hl : 1 ≤ L := le_max_left ..
  have hl' : 0 < L := one_pos.trans_le hl
  have hd' : 16 ≤ δ*L := (div_le_iff₀' hd).mp (le_max_right ..)
  have hn : Tendsto threshold atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (width_top.const_mul_atTop_of_neg (by norm_num : (-8:ℝ)<0))
  have he : Tendsto (fun m : ℕ => ENNReal.ofReal (2*(cost C L*(1/2)^m))) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        ).const_mul (cost C L)).const_mul 2))
  obtain ⟨m,hm,hm',hu⟩ := ((hn.eventually (ge_mem_nhds ha)).and
    ((he.eventually (gt_mem_nhds hv)).and
      ((width_top.const_mul_atTop hl').eventually (eventually_ge_atTop T)))).exists
  let u := L*width m
  have hu' : 0 < u := mul_pos hl' (width_pos _)
  let J := slide (-u) ⁻¹' K
  have hj : MeasurableSet J := by
    unfold J
    rw [shift]
    exact hK.preimage (measurable_id.add_const _)
  have he' : volume J = volume K := by
    unfold J
    rw [shift,measure_preimage_add_right]
  have hx (z) (hz : z ∈ J) : z 0 ∈ Ico u (u+a) ∧
      2*a ≤ z 2 ∧ a ≤ State.n z ∧ State.h z ≤ C := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh (slide (-u) z) hz
    change z 0+ -u ∈ Ico 0 a at h₁
    refine ⟨⟨by linarith [h₁.1],by linarith [h₁.2]⟩,h₂,h₃,?_⟩
    have h₅ := monotone hu'.le (slide (-u) z)
    rw [recover] at h₅
    exact h₅.trans h₄
  obtain ⟨z,hz,hz'⟩ := select hj (wandering (a := u) ha fun z hz =>
    ⟨(hx z hz).1.1,(hx z hz).1.2,(hx z hz).2.2.1⟩) hc hl hd' (m := m) (by
      intro z hz
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hx z hz
      exact ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith : 0 < z 2)) (sq_nonneg _),
        h₁.1,h₄,hm.trans h₃⟩) (by rwa [he'])
  exact ⟨slide (-u) z,hz,u,hu,hu'.le,by rw [recover];exact hz'⟩

end
end Tidal.LongWave
