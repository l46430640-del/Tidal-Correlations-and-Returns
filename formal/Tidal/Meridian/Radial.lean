import Tidal.Meridian.Law

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}
open AreaWave Amplify
variable {r d : Polar} {l : ℝ}
variable {u B : ℝ} {i : Fin 6}
open Landing

def logSpeed (o : Orbit) (κ t : ℝ) := -clock o κ t-log (o.n t)
def arc (o : Orbit) (κ θ t : ℝ) : Row := fun x =>
  image (logSpeed o κ t) (pose o t (θ+exp κ*x))
def sheet (o : Orbit) (κ θ : ℝ) : Sheet := fun p =>
  arc o κ θ (Barrier.time o p.1) p.2

theorem area (ht : o.a ≤ t) (κ : ℝ) : exp (-clock o κ t) * exp κ = o.R t := by
  rw [← exp_add,clock,show -(o.T t+κ)+κ = -o.T t by ring,o.area_eq ht]

theorem light (ht : o.a ≤ t) (κ : ℝ) :
    exp (logSpeed o κ t) = exp (-clock o κ t)/o.n t := by
  rw [logSpeed,exp_sub,exp_log (o.npos ht)]

theorem x₀ (ht : o.a ≤ t) (κ θ x : ℝ) (i : Fin 6) :
    exp (-clock o κ t)*deriv (col (arc o κ θ t) i) x =
      change (pose o t (θ+exp κ*x)) (pose o t (θ+exp κ*x)).turn 0 i := by
  let a := exp (-clock o κ t)
  let r := pose o t (θ+exp κ*x)
  have ha := exp_pos (-clock o κ t)
  have hd := change_at (across o t (θ+exp κ*x)) (o.npos ht) (sqrt_pos.mpr (o.φpos ht))
    (hasDerivAt_const 0 (logSpeed o κ t)) i
  let c (y : ℝ) := (y-x)/a
  have hc : HasDerivAt c (1/a) x := ((hasDerivAt_id' x).sub_const x).div_const a
  have hd' : HasDerivAt (fun u => image (logSpeed o κ t)
      (pose o t (line o t (θ+exp κ*x) u)) i) (change r r.turn 0 i) (c x) := by
    rw [show c x = 0 by simp [c]]
    rw [show line o t (θ+exp κ*x) 0 = θ+exp κ*x by simp [line]] at hd
    exact hd
  have hs : HasDerivAt (col (arc o κ θ t) i) (change r r.turn 0 i*(1/a)) x := by
    apply (hd'.comp x hc).congr_of_eventuallyEq
    filter_upwards with y
    simp only [col,arc,Function.comp_apply,line,c]
    rw [← area ht κ]
    unfold a
    field_simp
    ring_nf
  rw [hs.deriv]
  change a * (_*(1/a)) = change r r.turn 0 i
  have : 0 < a := ha
  field_simp

theorem log_deriv (ht : o.a ≤ t) (κ θ : ℝ) :
    HasDerivAt (logSpeed o κ) (lightRate (pose o t θ)) t := by
  apply (((o.dT ht).add_const κ).fun_neg.sub
    ((o.flow _ ht).hn.log (o.npos ht).ne')).congr_deriv
  simp only [lightRate,pose,sq_sqrt (o.φpos ht).le]
  ring

theorem d_arc (ht : o.a ≤ t) (κ θ x : ℝ) (i : Fin 6) :
    HasDerivAt (fun u => arc o κ θ u x i) (o.n t * rhs (arc o κ θ t) i x) t := by
  let r := pose o t (θ+exp κ*x)
  have hn := o.npos ht
  have hd : 0 < r.D := sqrt_pos.mpr (o.φpos ht)
  have ht' := change_at (temporal ht (θ+exp κ*x)) hn hd
    (log_deriv ht κ (θ+exp κ*x)) i
  apply ht'.congr_deriv
  have h₀ := law (pose_valid ht (θ+exp κ*x)) hd (logSpeed o κ t) i
  change _ + _ = o.n t * src (arc o κ θ t) i x at h₀
  have h₁ : vel (arc o κ θ t) i x = sign i * (exp (-clock o κ t)/o.n t) := by
    rw [vel,arc,speed,light ht]
  rw [rhs,h₁,mul_sub,← h₀,← x₀ ht κ θ x]
  field_simp
  ring

end
end Tidal.Meridian
