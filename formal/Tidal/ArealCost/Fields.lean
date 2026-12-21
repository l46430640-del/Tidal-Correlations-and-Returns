import Tidal.Science.Independence
import Tidal.Exposure.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ArealCost
noncomputable section
open scoped NNReal

open Real Causal
open Turn (Orbit)
variable {o : Orbit} {s t C M A B : ℝ}

def density (o : Orbit) (t : ℝ) := o.n (parameter o t)
def energy (o : Orbit) (t : ℝ) := o.h (parameter o t)
def shear (o : Orbit) (t : ℝ) := o.s (parameter o t)
def P (o : Orbit) (t : ℝ) := o.p (parameter o t)/density o t
def a (o : Orbit) (t : ℝ) := o.j (parameter o t)/density o t
def b (o : Orbit) (t : ℝ) := o.R (parameter o t)*cosh (shear o t)/density o t
def D (o : Orbit) (t : ℝ) := √(o.φ (parameter o t))/density o t

theorem pos (o : Orbit) (t : ℝ) : 0 < density o t := o.npos (parameter_mem ..)

theorem lapse (o : Orbit) (t : ℝ) : density o t ≤ energy o t := (o.n_lt (parameter_mem ..)).le

theorem speed (o : Orbit) (t : ℝ) :
    1+|P o t| ≤ 2 * (energy o t/density o t) := by
  have hn := pos o t
  rw [P,abs_div,abs_of_pos hn]
  have hp : |o.p (parameter o t)| ≤ energy o t := (o.p_lt (parameter_mem ..)).le
  field_simp
  linarith only [hp,lapse o t]

theorem constraint (o : Orbit) (t : ℝ) :
    P o t^2 + a o t^2 + D o t^2 = 4*(energy o t/density o t - 1) := by
  have hn := o.npos (parameter_mem o t)
  rw [P,a,D,div_pow,div_pow,div_pow,sq_sqrt (o.φpos (parameter_mem ..)).le,density,energy]
  field_simp
  have he := o.constraint (parameter_mem o t)
  unfold Turn.Orbit.e at he
  linarith only [he]

theorem difference (ht : o.T o.a ≤ t) :
    b o t^2 = a o t^2 + (exp (-t)/density o t)^2 := by
  have he : exp (-t) = o.R (parameter o t) := by
    simpa only [parameter_eq ht] using o.area_eq (parameter_mem o t)
  have hn := pos o t
  rw [b,a,Turn.Orbit.j,shear,he,div_pow,div_pow,div_pow,mul_pow,mul_pow,Real.cosh_sq]
  ring

theorem denergy (ht : o.T o.a < t) :
    HasDerivAt (energy o) (-(density o t)*a o t^2/2) t := by
  have hn := o.npos (parameter_mem o t)
  convert! (o.dh (parameter_mem o t)).comp t (Letter.dparameter ht) using 1
  unfold a density
  field_simp

theorem ddensity (ht : o.T o.a < t) :
    HasDerivAt (density o) (-density o t*D o t^2/2) t := by
  have hn := o.npos (parameter_mem o t)
  convert! (o.flow _ (parameter_mem o t)).hn.comp t (Letter.dparameter ht) using 1
  rw [D,div_pow,sq_sqrt (o.φpos (parameter_mem ..)).le,density]
  field_simp

end
end Tidal.ArealCost
