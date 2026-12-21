import Tidal.Surge.Golden

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}

def gold : ℝ := (√5-1)/2

theorem high : 1/2 < gold := by
  unfold gold
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sqrt_nonneg (5:ℝ)]

theorem fixed : gold^2+gold = 1 := by
  unfold gold
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem fold (hx : 1/2 ≤ x) (hu : x < 1) : kasner x = (1-x)/x :=
  min_eq_right ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))

theorem twice (hx : gold < x) (hu : x < √2/2) : x < kasner (kasner x) := by
  have hh : 1/2 < x := high.trans hx
  have hp : 0 < x := by linarith
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb : x < 1 := by nlinarith
  have h₁ : 0 < (1-x)/x := div_pos (sub_pos.mpr hb) hp
  have h₂ : 0 < 1-(1-x)/x := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  rw [fold hh.le hb,kasner,lt_min_iff,lt_div_iff₀ h₂,lt_div_iff₀ h₁]
  constructor
  · field_simp
    nlinarith only [hs,pow_lt_pow_left₀ hu hp.le (by decide : (2:ℕ) ≠ 0)]
  field_simp
  nlinarith only [fixed,hx,high]

theorem gap (a : Train) (h : limsup a.r atTop < √2/2) : limsup a.r atTop = gold := by
  refine le_antisymm ?_ (golden a)
  by_contra! hg
  obtain ⟨j,hj,ht⟩ := exists_seq_tendsto_limsup (lower a) (upper a)
  have hh : limsup a.r atTop < 1 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hk := (invert (show limsup a.r atTop ∈ Ioo (0:ℝ) 1 from ⟨positive_phase a,hh⟩)).1.1
  have h₁ := successor a ht hj (positive_phase a) hh
  have h₂ := successor a ((tendsto_add_atTop_nat 1).comp ht) h₁ hk ((restrict a hh).trans_lt hh)
  exact (twice hg h).not_ge (maximal a ((tendsto_add_atTop_nat 1).comp
    ((tendsto_add_atTop_nat 1).comp ht)) h₂)

theorem stays (h : limsup a.r atTop = gold) (hb : b < gold) :
    ∀ᶠ i in atTop, 1/2 ≤ a.r i → b < a.r (i+1) := by
  let c := max b (1/2)
  have hc : c < gold := max_lt hb high
  have hp : 0 < 1+c := by dsimp [c]; linarith [le_max_right b (1/2)]
  have hm : limsup a.r atTop < 1/(1+c) := by
    rw [h,lt_div_iff₀ hp]
    linarith only [fixed,mul_lt_mul_of_pos_left hc (by linarith [high] : 0 < gold)]
  obtain ⟨q,hq,hq'⟩ := exists_between hm
  have hq₀ := (positive_phase a).trans hq
  have hs : b - (1-q)/q < 0 := by
    rw [sub_neg,lt_div_iff₀ hq₀]
    linarith only [(lt_div_iff₀ hp).mp hq',mul_le_mul_of_nonneg_right
      (show b ≤ c from le_max_left ..) hq₀.le]
  filter_upwards [eventually_lt_of_limsup_lt hq (upper a),
    (follows a).eventually (lt_mem_nhds hs)] with i hi hi' hl
  rw [fold hl (a.observed i).2] at hi'
  have he : (1-q)/q ≤ (1-a.r i)/a.r i :=
    (div_le_div_iff₀ hq₀ (a.observed i).1).mpr (by linarith)
  linarith only [he,hi']

/-- The phase converges to the golden value, or the upper limit
reaches at least 1/√2. No typicality assumption is needed. -/
theorem alternative (a : Train) :
    Tendsto a.r atTop (𝓝 gold) ∨ √2/2 ≤ limsup a.r atTop := by
  rcases le_or_gt (√2/2) (limsup a.r atTop) with h|h
  · exact Or.inr h
  have hg := gap a h
  left
  rw [tendsto_order]
  refine ⟨fun b hb => ?_,fun c hc => eventually_lt_of_limsup_lt (hg.trans_lt hc) (upper a)⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp (stays hg (max_lt hb high))
  obtain ⟨j,hj,hji⟩ := ((strong a).and_eventually (eventually_ge_atTop i)).exists
  have hh (k) (hk : j ≤ k) : 1/2 ≤ a.r k := by
    induction k, hk using Nat.le_induction with
    | base => exact hj.le
    | succ k hk ih => exact (le_max_right ..).trans (hi k (hji.trans hk) ih).le
  filter_upwards [eventually_gt_atTop j] with k hk
  obtain _|k := k
  · omega
  exact (lt_of_le_of_lt (le_max_left ..) (hi k (by omega) (hh k (by omega))))

end
end Tidal.Surge
