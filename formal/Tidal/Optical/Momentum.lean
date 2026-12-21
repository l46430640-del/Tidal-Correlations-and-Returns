import Tidal.Optical.Profile

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

theorem moving {x : ℝ → ℝ} {v : ℝ} (ht : o.a ≤ t) (hx : HasDerivAt x v t) (c : ℝ) :
    HasDerivAt (fun s => A₁ o c s (x s))
      (-(shear o c t (x t))*o.φ t - waveA o t*sin (x t)*v) t := by
  convert! (dA₁ ht c (x t)).add ((dwave ht).mul (hx.cos.sub_const (cos (x t)))) using 1
  · ext s; simp only [Pi.add_apply,Pi.mul_apply,A₁]; ring
  ring

theorem momentum (hp : Flight o (mark o c m k) p) (ht : 0 ≤ t) (l : ℝ) (q : Plane) :
    let w := sample o c t l m k (p t 0) (p t 1) q
    HasDerivAt (piAt o c m k p) (o.R t / √(square w) * impulse w) t := by
  have hs := hp.zero.le.trans ht
  dsimp only
  rw [energy_at,impulse_at]
  apply (((hp.momentum ht).add ((moving hs (hp.angular ht) c).mul_const m)).add
    ((dA₂ hs).mul_const k)).congr_deriv
  simp only [Sky.force,Sky.L,Particle.shear_eq]
  change _ - (k - _ * m) * _ + _ + _ = _
  ring

end
end Tidal.Optical
