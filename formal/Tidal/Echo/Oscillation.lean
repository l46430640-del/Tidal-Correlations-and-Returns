import Tidal.Echo.Tails
import Tidal.Echo.Prefix

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

/-! For a continuous sequence of measurements, a dense supply
of points with limit a suffices to force a subsequential limit
of a for a residual set of parameters. -/

theorem oscillation {X : Type} [TopologicalSpace X] {w : X → ℕ → ℝ} {a : ℝ}
    (hc : ∀ n, Continuous (fun y => w y n))
    (hd : Dense {y | Tendsto (w y) atTop (𝓝 a)}) :
    ∀ᶠ y in residual X, MapClusterPt a atTop (w y) := by
  have hh : ∀ᶠ y in residual X, ∀ j k : ℕ, ∃ n ≥ k, dist (w y n) a < 1 / (j+1 : ℝ) := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun k => ?_
    refine residual_of_dense_open (isOpen_iff_mem_nhds.mpr fun y hy => ?_) (hd.mono ?_)
    · obtain ⟨n,hn,he⟩ := hy
      have hu := ((hc n).continuousAt.dist continuousAt_const).eventually
        (eventually_lt_nhds he)
      exact hu.mono fun z hz => ⟨n,hn,hz⟩
    intro y hy
    exact ((eventually_ge_atTop k).and (Metric.tendsto_nhds.mp hy _ (by positivity))).exists
  filter_upwards [hh] with y hy
  refine mapClusterPt_iff_frequently.mpr fun s hs => frequently_atTop.mpr fun k => ?_
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨n,hn,he⟩ := hy j k
  exact ⟨n,hn,ht (Metric.mem_ball.mpr (he.trans hj))⟩

open Letter (bits)
open Crossover (fraction count Base)

variable {x y : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem local_count (hf : ContinuousOn f E) (hb : ∀ y ∈ E, Base (f y))
    (x : ℝ) (n : ℕ) : Continuous fun y : E => fraction x (f y) n := by
  refine continuous_iff_continuousAt.mpr fun y => continuousAt_const.congr_of_eventuallyEq
    (f := fun _ => fraction x (f y) n) ?_
  filter_upwards [constant_prefix hf hb y n] with z eq
  unfold fraction count Deviation.diagSum
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have ht := (eq i (Finset.mem_range.mp hi).le).1
  unfold bits at ht
  simp only [Deviation.mismatch,Deviation.moves,Prod.map_apply,ht]
  rfl

theorem Joins.limit (h : Joins x y) {z a : ℝ}
    (ht : Tendsto (fraction z x) atTop (𝓝 a)) : Tendsto (fraction z y) atTop (𝓝 a) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h.stays
  have hv := ht.add (tendsto_const_nhds (x := count z y k-count z x k) |>.div_atTop
    tendsto_natCast_atTop_atTop)
  rw [add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [fraction,count,Deviation.diagSum,Finset.sum_range_add,← add_div]
  congr 1
  have he : ∑ i ∈ Finset.range j, Deviation.mismatch (Deviation.moves (k+i) (k+i) (z,x)) =
      ∑ i ∈ Finset.range j, Deviation.mismatch (Deviation.moves (k+i) (k+i) (z,y)) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [Deviation.mismatch,Deviation.moves,Prod.map_apply,hk (k+i) (by omega)]
      rfl
  rw [he]
  ring

theorem step_up (x y : ℝ) (n : ℕ) :
    (n+1:ℝ)*fraction x y (n+1) ≤ (n:ℝ)*fraction x y n + 1 := by
  have he (k : ℕ) : (k:ℝ)*fraction x y k = count x y k := by
    cases k with
    | zero => simp [count,Deviation.diagSum]
    | succ k => exact mul_div_cancel₀ _ (by positivity)
  rw [← Nat.cast_succ,he,he]
  unfold count Deviation.diagSum
  rw [Finset.sum_range_succ]
  exact add_le_add le_rfl (by unfold Deviation.mismatch; split <;> norm_num)

theorem fill {a b c : ℝ} (ha : MapClusterPt a atTop (fraction x y))
    (hb : MapClusterPt b atTop (fraction x y)) (h : c ∈ Icc a b) (hc : 0 ≤ c) :
    MapClusterPt c atTop (fraction x y) := by
  rcases h.1.eq_or_lt with rfl|hl
  · exact ha
  rcases h.2.eq_or_lt with rfl|hu
  · exact hb
  refine mapClusterPt_iff_frequently.mpr fun s hs hbad => ?_
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbad
  obtain ⟨M,hM⟩ := exists_nat_gt (1/r)
  obtain ⟨i,hi,he⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp ha _ (Iio_mem_nhds hl)) (max N M)
  obtain ⟨j,hj,hf⟩ := frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hb _ (Ioi_mem_nhds hu)) i
  refine (show c < fraction x y j from hf).not_ge (le_of_lt ?_)
  clear hf
  induction j, hj using Nat.le_induction with
  | base => exact he
  | succ n hn ih =>
    by_contra! hh
    refine hN (n+1) (by omega) (ht (Metric.mem_ball.mpr ?_))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh)]
    have hh' := (div_lt_iff₀ hr).mp (hM.trans_le
      (Nat.cast_le.mpr (show M ≤ n from by omega)))
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n+1:ℝ) by positivity)
    linarith only [step_up x y n,hh',hr,hc,mul_le_mul_of_nonneg_left ih.le
      (Nat.cast_nonneg (α := ℝ) n)]

end
end Tidal.Echo
