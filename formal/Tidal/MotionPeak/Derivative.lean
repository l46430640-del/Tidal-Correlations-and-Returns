import Tidal.Particle.Lift
import Tidal.Counting.Order
import Tidal.Passage.Drifting

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

/-! The logarithmic derivative of the Killing length along an observer.
Only the transverse speed and its first derivative occur. -/

def signal (r : Polar) (v : ℝ) := r.P*r.h+r.J*r.ζ*v

def slope (r : Polar) (v d : ℝ) :=
  (r.P*r.ζ+r.bend*v)^2-r.C^2+r.C*r.bend*(1-v^2)+r.J*r.ζ*(d-r.n*v)

def reading (o : Orbit) (γ w : ℝ → ℝ) (t : ℝ) := signal (pose o t (γ t)) (w t)

def length (o : Orbit) (γ : ℝ → ℝ) (t : ℝ) := U o t (γ t)

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {w : ℝ → ℝ}

theorem first (ht : o.a ≤ t) (hγ : HasDerivAt γ (o.R t*w t) t) :
    HasDerivAt (length o γ) (-reading o γ w t*length o γ t/2) t := by
  convert! d_U ht hγ using 1
  simp only [reading,signal,length,Polar.rates]
  ring

theorem second (ht : o.a ≤ t) (hγ : HasDerivAt γ (o.R t*w t) t)
    (hw : HasDerivAt w d t) :
    HasDerivAt (reading o γ w) (slope (pose o t (γ t)) (w t) d) t := by
  have h := temporal ht (γ t)
  have hs := (o.flow t ht).hs
  have hh := dtilt hs hγ
  have hz := dspin hs hγ
  let r := pose o t (γ t)
  have hh' : HasDerivAt (fun x => (pose o x (γ x)).h)
      (r.P*r.ζ^2+r.bend*w t*r.ζ) t := by
    convert! hh using 1
    unfold r
    rw [bend_eq]
    simp only [pose]
    ring
  have hz' : HasDerivAt (fun x => (pose o x (γ x)).ζ)
      (-r.P*r.h*r.ζ-r.bend*w t*r.h) t := by
    convert! hz using 1
    unfold r
    rw [bend_eq]
    simp only [pose]
    ring
  convert! (h.P.mul hh').add ((h.J.mul hz').mul hw) using 1
  simp only [r,slope,Polar.flow,Polar.bend,Pi.mul_apply]
  ring

end
end Tidal.MotionPeak
