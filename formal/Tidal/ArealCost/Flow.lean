import Tidal.ArealCost.Fields

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ArealCost
noncomputable section
open scoped NNReal

open Real Causal
open Turn (Orbit)
variable {o : Orbit} {s t C M A B : ℝ}

theorem dshear (ht : o.T o.a < t) :
    HasDerivAt (shear o) (P o t) t := by
  rw [P,div_eq_mul_inv]
  exact (o.flow _ (parameter_mem o t)).hs.comp t (Letter.dparameter ht)

theorem dP (ht : o.T o.a < t) :
    HasDerivAt (P o) (-a o t*b o t + D o t^2*P o t/2) t := by
  have hn := pos o t
  convert! ((o.flow _ (parameter_mem o t)).hp.comp t (Letter.dparameter ht)).div
    (ddensity ht) hn.ne' using 1
  unfold P a b Turn.Orbit.j shear
  change 0 < o.n (parameter o t) at hn
  unfold density
  rw [Function.comp_apply]
  field_simp
  ring

theorem dlog_n (ht : o.T o.a < t) :
    HasDerivAt (fun u => log (density o u)) (-D o t^2/2) t := by
  have hn := pos o t
  convert! (ddensity ht).log hn.ne' using 1
  field_simp

theorem dlog_D (ht : o.T o.a < t) :
    HasDerivAt (fun u => log (D o u)) (1+(D o t^2-P o t^2-a o t^2)/4) t := by
  have hd : (fun u => log (D o u)) =
      (fun u => log (o.φ (parameter o u))/2-log (density o u)) := by
    funext u
    have hp := o.φpos (parameter_mem o u)
    rw [D,log_div (by positivity) (pos _ _).ne',log_sqrt hp.le]
  rw [hd]
  have hn := o.npos (parameter_mem o t)
  have hφ := o.φpos (parameter_mem o t)
  convert! ((((o.flow _ (parameter_mem o t)).hφ.comp t (Letter.dparameter ht)).log
    hφ.ne').div_const 2).sub (dlog_n ht) using 1
  have he := constraint o t
  unfold density energy Turn.Orbit.h at he
  rw [Function.comp_apply]
  field_simp at he ⊢
  linarith only [he]

end
end Tidal.ArealCost
