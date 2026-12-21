import Tidal.Recover.Vertical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Collar Landing
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}
open Takeoff (circle)

def originalF (o : Orbit) (κ θ : ℝ) (p : Point) :=
  (original o (exp κ) (Barrier.time o p.1) θ) .f p.2
def originalQ (o : Orbit) (κ c θ : ℝ) (p : Point) :=
  potential o (exp κ) c (Barrier.time o p.1) (θ+exp κ*p.2)
def originalZ (o : Orbit) (κ θ : ℝ) (p : Point) := exp (-(Barrier.clock o κ p.1+originalF o κ θ p))

theorem coordinate (o : Orbit) (i : Fin 5) :
    ContDiff ℝ ∞ (fun p : Point => State.chart o (Barrier.time o p.1) i) :=
  (contDiff_apply ℝ ℝ i).comp ((Barrier.chart o).comp contDiff_fst)

theorem smoothF (o : Orbit) (κ θ : ℝ) : ContDiff ℝ ∞ (originalF o κ θ) := by
  have hs : ContDiff ℝ ∞ (fun p : Point => o.s (Barrier.time o p.1)) := coordinate o 1
  have hc (s θ : ℝ) : cosh s - cos θ*sinh s ≠ 0 := (Frame.cone_pos ..).ne'
  unfold originalF original
  simp only [circle,Frame.cone]
  fun_prop (disch := intros; apply hc)

theorem smoothQ (o : Orbit) (κ c θ : ℝ) : ContDiff ℝ ∞ (originalQ o κ c θ) := by
  have hp : ContDiff ℝ ∞ (fun p : Point => o.p (Barrier.time o p.1)) := coordinate o 2
  have hh : ContDiff ℝ ∞ (fun p : Point => o.h (Barrier.time o p.1)) := by
    have hs : ContDiff ℝ ∞ State.h := by
      unfold State.h State.n State.φ State.j State.R
      fun_prop (disch := intros; positivity)
    have he : (fun p : Point => o.h (Barrier.time o p.1)) =
        State.h ∘ (fun p : Point => State.chart o (Barrier.time o p.1)) :=
      funext fun p => (Flux.chart_h (Barrier.active o p.1)).symm
    rw [he]
    exact hs.comp ((Barrier.chart o).comp contDiff_fst)
  unfold originalQ potential
  fun_prop

theorem originalF_time (o : Orbit) (κ θ s x : ℝ) :
    HasDerivAt (fun v => originalF o κ θ (v,x))
      (Barrier.rate o s*AreaWave.w (Meridian.sheet o κ θ) (s,x)) s := by
  let t := Barrier.time o s
  let ψ := θ + exp κ*x
  have ht := Barrier.active o s
  have hn := o.npos ht
  have hd := ((Frame.dcone (o.flow _ ht).hs (hasDerivAt_const t ψ)).log
    (Frame.cone_pos _ _).ne').fun_neg
  apply (hd.comp s (Barrier.step o s)).congr_deriv
  simp only [AreaWave.w,Meridian.sheet,Meridian.arc,Meridian.image,
    AreaWave.pack,Matrix.cons_val,Frame.pose,Frame.tilt,Barrier.rate,ψ]
  have := Frame.cone_pos (o.s (Barrier.time o s)) (θ+exp κ*x)
  field_simp
  ring

theorem originalQ_time (o : Orbit) (κ c θ s x : ℝ) :
    HasDerivAt (fun v => originalQ o κ c θ (v,x))
      (Barrier.rate o s*(originalZ o κ θ (s,x)*AreaWave.u (Meridian.sheet o κ θ) (s,x))) s := by
  let t := Barrier.time o s
  let ψ := θ + exp κ*x
  have ht := Barrier.active o s
  have hn := o.npos ht
  have hd := ((((o.dh ht).const_mul 2).sub
    ((o.flow _ ht).hp.mul_const (cos ψ))).div_const (exp κ)).const_add c
  apply (hd.comp s (Barrier.step o s)).congr_deriv
  have hc := Frame.cone_pos (o.s (Barrier.time o s)) (θ+exp κ*x)
  simp only [AreaWave.u,Meridian.sheet,Meridian.arc,Meridian.image,AreaWave.pack,
    Matrix.cons_val,Frame.pose,Frame.tilt,Barrier.rate,originalZ,originalF,original,circle,
    Barrier.clock,neg_add,neg_neg,exp_add,exp_log hc,Orbit.j,ψ]
  rw [← Meridian.area ht κ]
  field_simp
  ring

end
end Tidal.Recover
