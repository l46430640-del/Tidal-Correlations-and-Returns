import Tidal.LongWave.Far

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

theorem draw (h₀ : y 0 = 0) (h₁ : y 1 = 0) (hp : 2*a < y 2)
    (ha : 0 < a) (hn : a < State.n y) (hh : State.h y < C)
    (hc : 1 ≤ C) (hd : 0 < δ) (hr : 0 < r) (T : ℝ) :
    ∃ z, Ready δ z ∧ T ≤ z 0 ∧ z 1 = 0 ∧ dist (crossData z) (crossData y) < r := by
  have hc' := one_pos.trans_le hc
  have hc'' : 0 < constant C := by unfold constant; positivity
  obtain ⟨t,ht,ht'⟩ := exists_between (div_pos (lt_min ha (half_pos hr)) hc'')
  rw [lt_div_iff₀' hc'',lt_min_iff] at ht'
  obtain ⟨d,hd',hw⟩ := window_small h₀ hp ha hn hh (half_pos hr)
  obtain ⟨x,hx,u,hu,hu',hz⟩ := far ha hc hd T (open_window ..).measurableSet
    (positive h₀ h₁ hd'.1 (mul_pos ha ht)) (hw _)
  obtain ⟨hx₀,hx₂,_,hx₃⟩ := hw _ _ hx
  let z := slide u x
  have hT : T ≤ z 0 := by change T ≤ x 0+u; linarith only [hu,hx₀.1]
  have h₀' : 0 ≤ z 0 := add_nonneg hx₀.1 hu'
  have hh' := (monotone hu' x).trans hx₃
  obtain ⟨s,hs,he⟩ := crossing hh' h₀' ha hx₂ ht ht'.1.le
    (show z 1 ∈ Icc (-a*t) 0 by rw [neg_mul]; exact Ioo_subset_Icc_self hx.2)
  refine ⟨_,hz.shift hs.1,hT.trans (elapsed hz.1 hs.1).1,he,?_⟩
  have h₂ := (project (flow s z) z).trans ((drift hz.1 h₀' hh' hs.1).trans
    (mul_le_mul_of_nonneg_left hs.2 hc''.le))
  have h₃ : dist (crossData z) (crossData y) < r/2 := by
    rw [show crossData z = crossData x from section_slide ..]
    exact (project x y).trans_lt ((mem_ball.mp hx.1.1).trans hd'.2)
  exact lt_of_le_of_lt (dist_triangle _ (crossData z) _)
    ((add_lt_add (h₂.trans_lt ht'.2) h₃).trans_eq (add_halves _))

theorem approach (h₀ : y 0 = 0) (h₁ : y 1 = 0) (hp : 0 < y 2) (hd : 0 < δ) :
    ∃ (w : ℕ → Orbit) (C : ℕ → ℝ), (∀ k, Generic.Survey (w k) (C k)) ∧
      (∀ k, (w k).s 0 = 0 ∧ Balanced δ (State.chart (w k) 0)) ∧
      Tendsto (fun k => (w k).T 0) atTop atTop ∧
      Tendsto (fun k => crossData (State.chart (w k) 0)) atTop (𝓝 (crossData y)) := by
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min (half_pos hp)
    (show 0 < State.n y from exp_pos _))
  rw [lt_min_iff] at hh
  have he (k : ℕ) : ∃ z, Ready δ z ∧ (k:ℝ) ≤ z 0 ∧ z 1 = 0 ∧
      dist (crossData z) (crossData y) < (1/2:ℝ)^k :=
    draw h₀ h₁ (by linarith [hh.1] : 2*a < y 2) ha hh.2
      (lt_max_of_lt_right (by linarith : State.h y < State.h y+1)) (le_max_left ..) hd
      (by positivity) k
  choose z hz ht hs hu using he
  choose w D hw h using fun k => (hz k).survey
  refine ⟨w,D,hw,fun k => ⟨(congrFun (h k) 1).trans (hs k),by rw [h]; exact (hz k).2.1⟩,
    tendsto_atTop_mono (fun k => (ht k).trans_eq (congrFun (h k) 0).symm)
      tendsto_natCast_atTop_atTop,?_⟩
  simp_rw [h]
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (hu i).le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))

end
end Tidal.LongWave
