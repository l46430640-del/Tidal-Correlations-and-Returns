import Tidal.Barrier.Variable

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Barrier
noncomputable section
open scoped NNReal

open Real Turn
open scoped ContDiff ENat
variable {o : Orbit} {s t u v K κ A P R e L : ℝ}

/-- A smooth, decreasing parametrization of a closed radial time
interval. At its leftmost physical slice a zero derivative suffices. -/
def time (o : Orbit) (s : ℝ) := o.a+s^2
def start (o : Orbit) (t : ℝ) := -√(t-o.a)
def rate (o : Orbit) (s : ℝ) := 2*s*o.n (time o s)
def clock (o : Orbit) (κ s : ℝ) := Landing.clock o κ (time o s)

theorem active (o : Orbit) (s : ℝ) : o.a ≤ time o s := le_add_of_nonneg_right (sq_nonneg _)

theorem step (o : Orbit) (s : ℝ) : HasDerivAt (time o) (2*s) s := by
  apply (((hasDerivAt_id' s).pow 2).const_add o.a).congr_deriv
  simp

theorem dclock (o : Orbit) (κ s : ℝ) :
    HasDerivAt (clock o κ) (rate o s) s := by
  exact ((((o.dT (active o s)).add_const κ).comp s (step o s))).congr_deriv (mul_comm _ _)

theorem initial (ht : o.a ≤ t) : time o (start o t) = t := by
  rw [time,start,neg_sq,sq_sqrt (sub_nonneg.mpr ht),add_sub_cancel]

theorem reach (hu : u ∈ Icc o.a t) : start o u ∈ Icc (start o t) 0 :=
  ⟨neg_le_neg (sqrt_le_sqrt (sub_le_sub_right hu.2 _)),neg_nonpos.mpr (sqrt_nonneg _)⟩

theorem range (ht : o.a ≤ t) (hs : s ∈ Icc (start o t) 0) :
    time o s ∈ Icc o.a t := by
  refine ⟨active ..,?_⟩
  have he : s^2 ≤ (start o t)^2 := sq_le_sq.mpr (by
    rw [abs_of_nonpos hs.2,abs_of_nonpos (hs.1.trans hs.2)]; exact neg_le_neg hs.1)
  have hu := initial ht
  unfold time at *
  linarith

theorem negative (o : Orbit) (hs : s ≤ 0) : rate o s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le hs)
    (o.npos (active ..)).le

theorem chart (o : Orbit) : ContDiff ℝ ∞ (fun s => State.chart o (time o s)) := by
  let f := fun s => State.chart o (time o s)
  have hd (s) : HasDerivAt f ((2*s) • State.field (f s)) s :=
    (State.chart_deriv o (active o s)).scomp s (step o s)
  have hm : Differentiable ℝ f := fun s => (hd s).differentiableAt
  apply contDiff_infty.mpr
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr hm.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hm,?_,?_⟩
    · simp
    · change ContDiff ℝ k (deriv f)
      rw [show deriv f = _ from funext fun s => (hd s).deriv]
      exact (by fun_prop : ContDiff ℝ k (fun s : ℝ => 2*s)).smul (State.smooth.comp ih)

theorem smooth_clock (o : Orbit) (κ : ℝ) : ContDiff ℝ ∞ (clock o κ) :=
  ((contDiff_apply ℝ ℝ 0).comp (chart o)).add contDiff_const

end
end Tidal.Barrier
