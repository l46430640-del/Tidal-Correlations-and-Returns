import Tidal.Returns.Global
import Tidal.FreeFall.Proper
import Tidal.Poles.Blowup

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

theorem signal (h : Copy s r t z) :
    s.index (r.site t z) = S (pose r.o t (r.angle z)) := by
  rw [h.index,Reference.polar,Reference.ell,physical_index (pose_valid h.1 _) (lapse_pos h.1 _)]

theorem still (h : Copy s r t z) (hs : sin (r.angle z) = 0) :
    (∀ i j, (s.physical (r.site t z) i j).im = 0) ∧
    (s.index (r.site t z)).im = 0 ∧ (s.index (r.site t z)).re ∈ Icc (0:ℝ) 1 := by
  rw [signal h,h.physical]
  refine ⟨fun i j => ?_,(Poles.index h.1 hs).2⟩
  simp [Reference.polar,Tides.physical,Weyl,(Poles.quiet h.1 hs).1 i j,
    ← Complex.ofReal_pow,← Complex.ofReal_inv]

theorem stationary (h : Copy s r t z) (hs : sin (r.angle z) = 0) :
    FreeFall.Parallel s (fun _ => z) (fun _ => Poles.normal) (r.clock t) := by
  have hy : AreaWave.y s.g.v (r.site t z) = 0 := by
    rw [h.components.2.1]
    simp [Reference.polar,pose,Polar.rates,spin,hs]
  have hz : AreaWave.z s.g.v (r.site t z) = 0 := by
    rw [h.components.2.2.2.1]
    simp [Reference.polar,pose,Polar.rates,spin,hs]
  refine ⟨by norm_num [Particle.Velocity.unit,Poles.normal],?_,?_⟩
  · simpa [Poles.normal] using hasDerivAt_const (r.clock t) z
  intro i
  have hv : Particle.acceleration (s.rates (r.site t z)) Poles.normal i = 0 := by
    cases i <;> simp [Particle.acceleration,contract,Poles.normal,
      Particle.Velocity.atAxis,gamma,Model.rates,Vacuum.form,hy,hz]
  rw [show (r.clock t,z) = r.site t z from rfl,hv,zero_div]
  exact hasDerivAt_const ..

theorem variation (h : Normal s r z) (hs : sin (r.angle z) = 0) (a : ℂ) :
    ¬ ∀ᶠ T in atTop, s.index (T,z) = a := by
  intro he
  apply Poles.changes r.o hs a
  filter_upwards [h,r.late.eventually he] with t ht hv
  exact (signal ht).symm.trans hv

theorem strong (h : Normal s r z) (hs : sin (r.angle z) = 0) :
    Tendsto (fun T => (s.scalar (T,z)).re) atTop atTop := by
  apply Reference.transfer (r := r)
  refine ((Poles.diverges r.o hs).const_mul_atTop (pow_pos (r.positive s) 4)).congr' ?_
  filter_upwards [h] with t ht
  change _ = (s.scalar (r.site t z)).re
  rw [ht.scalar,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

end
end Tidal.Returns
