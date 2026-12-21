import Tidal.Meridian.Radial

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

def chart (κ : ℝ) (p : Turn.State × ℝ) : AreaWave.State :=
  let x := p.1
  let a := tilt (x 1) p.2
  let b := spin (x 1) p.2
  let u := x 2/exp (x 3)
  let v := Turn.State.j x/exp (x 3)
  pack (-(x 0+κ)-x 3) (2*(x 4/2-x 3)-log 2) (-u*a) (-v*b) (-v*a) (u*b)

set_option maxHeartbeats 500000 in
theorem smooth_chart (κ : ℝ) : ContDiff ℝ ∞ (chart κ) := by
  have hc (s θ : ℝ) : cosh s - cos θ*sinh s ≠ 0 := (cone_pos ..).ne'
  apply contDiff_pi.mpr; intro i
  fin_cases i <;> simp [chart,pack,Turn.State.j,Turn.State.R,tilt,spin,cone] <;>
    fun_prop (disch := intros; first | apply hc | exact exp_ne_zero _)

theorem express (ht : o.a ≤ t) (κ θ x : ℝ) :
    arc o κ θ t x = chart κ (Turn.State.chart o t,θ+exp κ*x) := by
  have hj : Turn.State.j (Turn.State.chart o t) = o.j t :=
    congrArg (· * sinh (o.s t)) (o.area_eq ht)
  simp only [arc,chart,hj,image,pose,log_sqrt (o.φpos ht).le,logSpeed,clock]
  simp [Turn.State.chart,exp_log (o.npos ht)]

theorem smooth (o : Orbit) (κ θ : ℝ) : ContDiff ℝ ∞ (sheet o κ θ) := by
  have he : sheet o κ θ = (chart κ) ∘ fun p : Weaver.Point =>
      (Turn.State.chart o (Barrier.time o p.1),θ+exp κ*p.2) :=
    funext fun p => express (Barrier.active o p.1) κ θ p.2
  rw [he]
  exact (smooth_chart κ).comp (((Barrier.chart o).comp contDiff_fst).prodMk (by fun_prop))

theorem driven (hp : exp κ*P = 2*π) (o : Orbit) (θ : ℝ) :
    Evolve.Driven (sheet o κ θ) (Barrier.rate o) P := by
  refine ⟨smooth ..,fun s x => ?_,fun s x i => ?_⟩
  · have he : θ+exp κ*(x+P) = θ+exp κ*x+2*π := by rw [mul_add,hp,add_assoc]
    simp [Evolve.row,sheet,arc,pose,he,tilt,spin,cone]
  · apply ((d_arc (Barrier.active o s) κ θ x i).comp s (Barrier.step o s)).congr_deriv
    rw [show Evolve.row (sheet o κ θ) s = arc o κ θ (Barrier.time o s) from rfl,Barrier.rate]
    ring

end
end Tidal.Meridian
