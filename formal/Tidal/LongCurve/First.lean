import Tidal.LongCurve.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}

theorem gradient (hd : 0 < d) (hx : x₀ ∈ Ioo d (P-d)) (g : World) (E : ℝ) (w : State) :
    (patch g E P d w).p .F x₀ =
      exp (-Insertion.scale g E w)*w 2*sin (w 1+w 0*x₀) := by
  have hc : Continuous (fun t => sin (w 1+w 0*t)) := by fun_prop
  have ht : HasDerivAt (primitive (w 1) (w 0)) (sin (w 1+w 0*x₀)) x₀ := by
    rw [show primitive (w 1) (w 0) = fun x => ∫ t in (0:ℝ)..x, sin (w 1+w 0*t) from
      funext (integral _ _)]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  change deriv (Insertion.shear g E P d w) x₀ = _
  apply HasDerivAt.deriv
  apply ((ht.const_mul (exp (-Insertion.scale g E w)*w 2)).const_add (g.q (0,0))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp [Insertion.shear,plateau hd hy]

theorem flat (hm : 2 ≤ m) (E : ℝ) :
    HasDerivAt (frequency m E) 0 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).pow m).const_mul (exp E)).congr_deriv
  simp [zero_pow (by omega : m-1 ≠ 0)]

theorem slope (hd : 0 < d) (hx : x₀ ∈ Ioo d (P-d)) (hm : 2 ≤ m)
    (g : World) (E : ℝ) (v : Datum) :
    HasDerivAt (fun ε => (patch g E P d (input m g E v ε)).p .F x₀)
      (exp (-g.f (E,0))*momentum g E) 0 := by
  let f := input m g E v
  have hi : DifferentiableAt ℝ f 0 := (smooth m g E v).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (fun w : State => exp (-Insertion.scale g E w)*w 2) (f 0) := by
    unfold Insertion.scale Insertion.delta
    fun_prop
  have hc := ((hasDerivAt_id' (0:ℝ)).add ((flat hm E).mul_const x₀)).sin
  have he := (hl.comp 0 hi).hasDerivAt.mul hc
  simp_rw [gradient hd hx]
  apply he.congr_deriv
  have hh : Insertion.delta g E (f 0) = 0 := by
    simp [f,at_zero hm,Insertion.delta,origin,log_twist]
  simp [Function.comp_apply,frequency,zero_pow (by omega : m ≠ 0),Insertion.scale,hh]
  rw [show f 0 = origin g E from at_zero hm ..]
  rfl

end
end Tidal.LongCurve
