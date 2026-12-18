import Tidal.Assembly.Joint

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling (peak peak_pos)


variable {δ d C σ : ℝ} {u : Flux.Base} {S U P : Set ℝ}
    {N : Assembly δ d C σ u S} {l : S}

/-- A property which holds eventually for every fixed pair of
bounds on the lag and the intervening ones holds at density one. -/
theorem Lag.vanish (hg : N.Lag) (hc : N.Precision)
    (hU : U ⊆ N.changes l) (hu : MeasurableSet U) (hd : RightFull U)
    (hp : ∀ L k : ℕ, ∀ᶠ ε in 𝓝[U] 0,
      (N.positions l ε).1 ≤ (N.positions l ε).2+L → N.linkedOnes l ε ≤ k → ε ∈ P) :
    ∃ V ⊆ U, MeasurableSet V ∧ RightFull V ∧ V ⊆ P := by
  let H := toMeasurable volume Pᶜ
  refine ⟨U \ H,sdiff_subset,hu.diff (measurableSet_toMeasurable ..),right_remove hd ?_,
    fun ε he => by_contra fun hh => he.2 (subset_toMeasurable _ _ hh)⟩
  apply Metric.tendsto_nhds.mpr
  intro v hv
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 13/20) (by norm_num : (13/20:ℝ) < 1)).const_mul 6
  rw [mul_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((ht.eventually_lt_const (half_pos hv)).and (eventually_gt_atTop 0)).exists
  have hv' : 6/5*peak k < v/2 := by linarith only [hk,(Spelling.bounds k).2,peak_pos k]
  have hpos : 0 ≤ 6/5*peak k := by have := peak_pos k; positivity
  have hh := hg.allow (P := P) hU hd hpos (fun _ hr => hc.matched l hr hk') (by
    intro L
    filter_upwards [self_mem_nhdsWithin,hp L k] with ε he ha hl hn
    exact ha hl (le_of_not_gt fun h => hn ⟨hU he,h.le⟩)) (half_pos hv)
  filter_upwards [self_mem_nhdsWithin,hh] with r hr he
  have hr' : 0 < r := hr
  unfold H
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),inter_comm,
    Measure.measure_toMeasurable_inter_of_sFinite measurableSet_Ioo,inter_comm,div_lt_iff₀ hr']
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) he).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hv']) hr')

/-- One density-one set works for an unbounded consecutive run of
rounds. Neither the tests nor the choice of precision need be measurable. -/
theorem Lag.advance (hg : N.Lag) (hc : N.Precision)
    (hU : U ⊆ N.changes l) (hu : MeasurableSet U) (hd : RightFull U)
    {Q : ℕ → ℝ → Prop} (hp : ∀ n w : ℕ, ∀ᶠ ε in 𝓝[U] 0,
      (N.positions l ε).1 ≤ (N.positions l ε).2+n → N.linkedOnes l ε ≤ n → Q w ε) :
    ∃ V ⊆ U, MeasurableSet V ∧ RightFull V ∧ ∀ w, ∀ᶠ ε in 𝓝[V] 0, Q w ε := by
  let safe (ε : ℝ) (n : ℕ) := ∀ w ≤ n,
    (N.positions l ε).1 ≤ (N.positions l ε).2+n → N.linkedOnes l ε ≤ n → Q w ε
  let bound (ε : ℝ) := Nat.findGreatest (safe ε) ⌈m ε⌉₊
  have ht := tendsto_nat_ceil_atTop.comp (m_top.mono_left (nhdsWithin_mono 0
    (hU.trans (N.model 0 l).selection.law.positive)))
  have hb (n : ℕ) : ∀ᶠ ε in 𝓝[U] 0, n ≤ bound ε ∧ safe ε (bound ε) := by
    filter_upwards [ht.eventually (eventually_ge_atTop n),
      eventually_all.mpr (fun w : Fin (n+1) => hp n w)] with ε he hh
    have hs : safe ε n := fun w hw => hh ⟨w,Nat.lt_succ_of_le hw⟩
    exact ⟨Nat.le_findGreatest he hs,Nat.findGreatest_spec he hs⟩
  obtain ⟨V,hV,hv,hf,hs⟩ := hg.vanish hc hU hu hd
    (P := {ε | ∀ w ≤ bound ε, Q w ε}) (by
      intro L k
      filter_upwards [hb (max L k)] with ε hh hl hk w hw
      exact hh.2 w hw (by omega) (by omega))
  refine ⟨V,hV,hv,hf,fun w => ?_⟩
  filter_upwards [self_mem_nhdsWithin,(hb w).filter_mono (nhdsWithin_mono _ hV)] with ε he hh
  exact hs he w hh.1

end
end Tidal.Letter.Assembly
