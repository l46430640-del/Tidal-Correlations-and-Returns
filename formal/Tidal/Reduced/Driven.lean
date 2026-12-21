import Tidal.Reduced.Compare
import Tidal.Recover.Profile

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon

/-- Trajectory tests for the six diagonal variables, using only
a time derivative and the ordinary angular derivative. -/
theorem directional {v : AreaWave.Sheet} (h : Evolve.Driven v σ P)
    (i : Fin 6) (hl : R p.1 = p.2)
    (hd : HasDerivAt R (σ p.1 * AreaWave.speeds (v p) i) p.1) :
    HasDerivAt (fun t => v (t,R t) i) (σ p.1 * AreaWave.force (v p) i) p.1 := by
  have hh := (h.field i).differentiable (by simp) p
  have hm := Weaver.motion hh (hasDerivAt_id' p.1) hd (by simp [hl])
  have ht := (Weaver.radial hh).unique (h.law p.1 p.2 i)
  have hx : deriv (Amplify.col (Evolve.row v p.1) i) p.2 = ang (Evolve.coord v i) p :=
    (Weaver.angular hh).deriv
  apply hm.congr_deriv
  rw [ht,Amplify.rhs,hx]
  change 1*(σ p.1*(AreaWave.force (v p) i - AreaWave.speeds (v p) i*
    ang (Evolve.coord v i) p))+_ = _
  ring

theorem vertical {F : Scalar} (h : ContDiff ℝ ∞ F)
    (ht : HasDerivAt (fun s => F (s,p.2)) v p.1)
    (hl : R p.1 = p.2) (hd : HasDerivAt R 0 p.1) :
    HasDerivAt (fun s => F (s,R s)) v p.1 := by
  have hh := h.differentiable (by simp) p
  apply (Weaver.motion hh (hasDerivAt_id' p.1) hd (by simp [hl])).congr_deriv
  rw [one_mul,zero_mul,add_zero]
  exact (Weaver.radial hh).unique ht

structure Pulled (P : ℝ) (τ σ : ℝ → ℝ) (g : World) : Prop where
  driven : Evolve.Driven g.v σ P
  first : ContDiff ℝ ∞ g.f
  second : ContDiff ℝ ∞ g.q
  height : ∀ p : Point, HasDerivAt (fun s => g.f (s,p.2)) (σ p.1 * AreaWave.w g.v p) p.1
  shear : ∀ p : Point, HasDerivAt (fun s => g.q (s,p.2))
    (σ p.1 * (exp (-(τ p.1+g.f p))*AreaWave.u g.v p)) p.1

theorem Pulled.smooth (h : Pulled P τ σ g) : ContDiff ℝ ∞ (full g) := by
  apply contDiff_pi.mpr
  rintro (i|i)
  · exact h.driven.field i
  cases i
  · exact h.first
  exact h.second

theorem Pulled.tracks (h : Pulled P τ σ g) (p : Point) : Horizon.tracks system τ σ (full g) p := by
  rintro (i|i) l hl hd
  · exact directional h.driven i hl hd
  cases i
  · change HasDerivAt l (σ p.1*0) p.1 at hd
    rw [mul_zero] at hd
    exact vertical h.first (h.height p) hl hd
  change HasDerivAt l (σ p.1*0) p.1 at hd
  rw [mul_zero] at hd
  exact vertical h.second (h.shear p) hl hd

end
end Tidal.Reduced
