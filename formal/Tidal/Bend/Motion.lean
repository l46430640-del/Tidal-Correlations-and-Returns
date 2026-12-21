import Tidal.Bend.Gradient

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bend
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical Photon
open scoped Classical ContDiff RealInnerProductSpace
open Memory
variable {o : Orbit} {t c l m k a b C d δ ε : ℝ} {z w : Space} {g : FinalGauge o c}
  {X Y : Film}

def angle (o : Orbit) (l : ℝ) (X : Film) (t : ℝ) := (atDial o l X t).1.2 0
def momentum (g : FinalGauge o c) (l : ℝ) (X : Film) (t : ℝ) := mechanical g (atDial o l X t)


theorem final_angle (h : Travel o l) (X : Film) :
    Tendsto (angle o l X) atTop (𝓝 ((X 1).1.2 0)) :=
  ((show Continuous (fun z : Space => z.1.2 0) by fun_prop).tendsto _).comp
    ((dial_clock h).tendsto X)

theorem final_momentum (h : Travel o l) (g : FinalGauge o c) (X : Film) :
    Tendsto (momentum g l X) atTop (𝓝 (mechanical g (X 1))) :=
  ((mechanical_continuous g).tendsto _).comp ((dial_clock h).tendsto X)

variable (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (hz : X 0 ∈ alive a)
include h hx

theorem constant (t : ℝ) : (atDial o l X t).1.1 = (X 0).1.1 :=
  all_momenta h hx _ 0

include hz

theorem velocities (g : FinalGauge o c) (ht : 0 < t) :
    HasDerivAt (angle o l X) (angular o c a t (atDial o l X t)) t ∧
    HasDerivAt (momentum g l X) (force g a t (atDial o l X t)) t := by
  let z := atDial o l X t
  let v := o.R t • field (shell o c a t z)
  have hd : HasDerivAt (atDial o l X) v t := by
    have hh := (Photon.rate h hx hz ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [field_time h _ _ _ one_pos,div_one] at hh
    exact hh
  have he : HasDerivAt (fun s => (atDial o l X s).1.2) v.1.2 t :=
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.fst ℝ Launch Plane).hasFDerivAt.comp_hasDerivAt t hd)
  have hy := hasDerivAt_pi.mp he 0
  have hp := hasDerivAt_pi.mp he 1
  obtain ⟨hu,hf⟩ := field_components g (h.zero.le.trans ht.le) a z
  refine ⟨hy.congr_deriv hu,?_⟩
  have hh := (hp.sub (((hy.cos.const_mul g.wave).const_add g.dc).mul_const (z.1.1 0))).sub_const
    (2*o.n o.a*z.1.1 1)
  apply (hh.congr_deriv hf).congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change (atDial o l X s).1.2 1 - g.first (angle o l X s)*(atDial o l X s).1.1 0 -
    2*o.n o.a*(atDial o l X s).1.1 1 =
    (atDial o l X s).1.2 1 - g.first (angle o l X s)*z.1.1 0 - 2*o.n o.a*z.1.1 1
  unfold z
  rw [constant h hx s,constant h hx t]

end
end Tidal.Bend
