import Tidal.Causal.Reach
import Tidal.Motion.Parameter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

variable {o : Orbit} {A B t C : ℝ}

def arrival (o : Orbit) (u : ℝ) := o.T (u+o.a)

theorem ordered (o : Orbit) : StrictMonoOn (arrival o) (Ici 0) :=
  fun _ ha _ hb h => o.T_strict (mem_Ici.mpr (le_add_of_nonneg_left (mem_Ici.mp ha)))
    (mem_Ici.mpr (le_add_of_nonneg_left (mem_Ici.mp hb))) (add_lt_add_left h _)

def parameter (o : Orbit) (T : ℝ) :=
  Motion.atTime (arrival o) (max (o.T o.a) T) + o.a

theorem on_ray (o : Orbit) {A : ℝ} (ha : o.T o.a ≤ A) :
    0 ≤ Motion.atTime (arrival o) A ∧ arrival o (Motion.atTime (arrival o) A) = A := by
  obtain ⟨v,hv,he⟩ := covers o ha
  apply Function.invFunOn_pos (s := Ici (0:ℝ))
  exact ⟨v-o.a,mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hv)),by rw [arrival,sub_add_cancel,he]⟩

theorem parameter_mem (o : Orbit) (A : ℝ) : o.a ≤ parameter o A :=
  le_add_of_nonneg_left (on_ray o (le_max_left _ _)).1

theorem parameter_eq (h : o.T o.a ≤ A) : o.T (parameter o A) = A := by
  rw [parameter,max_eq_right h]
  exact (on_ray _ h).2

theorem parameter_cont (o : Orbit) : Continuous (parameter o) :=
  ((Motion.inverse_cont (s := Ici (o.T o.a)) (ordered o) (fun _ ha => on_ray o ha)).comp_continuous
    (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))).add continuous_const

def radialSpeed (o : Orbit) (T : ℝ) := exp (-T)/o.n (parameter o T)
def horizon (o : Orbit) (A : ℝ) := ∫ T in Ioi A, radialSpeed o T
def radius (o : Orbit) (A B : ℝ) := ∫ T in A..B, radialSpeed o T

theorem at_area (ht : o.a ≤ t) : radialSpeed o (o.T t) = o.R t/o.n t := by
  have he := o.T_strict.injOn (parameter_mem o (o.T t)) ht
    (parameter_eq (o.T_le le_rfl ht))
  rw [radialSpeed,he,o.area_eq ht]

theorem positive (o : Orbit) (T : ℝ) : 0 < radialSpeed o T :=
  div_pos (exp_pos _) (o.npos (parameter_mem _ _))

theorem continuous_speed (o : Orbit) : Continuous (radialSpeed o) :=
  continuous_iff_continuousAt.mpr fun T =>
    ((Real.continuous_exp.comp (continuous_id.neg : Continuous (-id : ℝ → ℝ))).continuousAt).div
      ((o.flow _ (parameter_mem o T)).hn.continuousAt.comp (parameter_cont o).continuousAt)
      (o.npos (parameter_mem _ _)).ne'

theorem dradius (o : Orbit) (A B : ℝ) : HasDerivAt (radius o A) (radialSpeed o B) B :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_speed o).intervalIntegrable _ _)
    ((continuous_speed o).stronglyMeasurableAtFilter _ _) (continuous_speed o).continuousAt

theorem smooth_radius (o : Orbit) (A : ℝ) : ContDiff ℝ 1 (radius o A) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (dradius _ _ _).differentiableAt,
    (continuous_speed o).congr fun t => (dradius o A t).deriv.symm⟩

theorem envelope (h : Tail o C) (ha : o.T o.a ≤ A) :
    radialSpeed o A ≤ exp ((-1/2)*A) := by
  obtain ⟨t,ht,rfl⟩ := covers o ha
  rw [at_area ht,show -1/2*o.T t = -(o.T t/2) by ring,div_le_iff₀ (o.npos ht),mul_comm]
  exact h.speed ht

theorem finite (h : Tail o C) (ha : o.T o.a ≤ A) :
    IntegrableOn (radialSpeed o) (Ioi A) := by
  have hg := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) A
  apply Integrable.mono' hg (continuous_speed o).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (positive _ _)]
  exact envelope h (ha.trans (mem_Ioi.mp hx).le)

theorem horizon_bound (h : Tail o C) (ha : o.T o.a ≤ A) : horizon o A ≤ reach A := by
  have hn : (-1:ℝ)/2 < 0 := by norm_num
  refine (setIntegral_mono_on (finite h ha) (integrableOn_exp_mul_Ioi hn A) measurableSet_Ioi
    fun x hx => envelope h (ha.trans (mem_Ioi.mp hx).le)).trans_eq ?_
  rw [integral_exp_mul_Ioi hn,reach,show (-1:ℝ)/2*A = -(A/2) by ring]
  ring

theorem truncated (h : Tail o C) (ha : o.T o.a ≤ A) (hb : A ≤ B) :
    radius o A B = horizon o A - horizon o B :=
  (intervalIntegral.integral_Ioi_sub_Ioi (finite h ha) hb).symm

theorem tends (h : Tail o C) (ha : o.T o.a ≤ A) :
    Tendsto (radius o A) atTop (𝓝 (horizon o A)) := by
  have he : Tendsto (horizon o) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx => .of_forall fun _ => hx.trans_le
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => (positive _ _).le),fun x hx => ?_⟩
    filter_upwards [eventually_ge_atTop (o.T o.a),reach_small hx] with t ht h'
    exact (horizon_bound h ht).trans_lt h'
  rw [← sub_zero (horizon o A)]
  exact (tendsto_const_nhds.sub he).congr' ((eventually_ge_atTop A).mono fun _ hb =>
    (truncated h ha hb).symm)

end
end Tidal.Causal
