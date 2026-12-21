import Tidal.LongWave.First

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

def driftRate (b C : ℝ) := b/(4*C+2*b)
def delay (o : Orbit) (C : ℝ) := o.T o.a/(2*C)

structure Entry (o : Orbit) (a b C : ℝ) : Prop where
  start : o.a = 0
  node : o.s o.a = 0
  bound : o.h o.a ≤ C
  forward : 2*a ≤ o.p o.a
  minimum : 0 < a
  density : 0 < b
  unit : b ≤ 1
  chosen : 4*C*b ≤ a^2
  late : 0 ≤ o.T o.a
  small : exp (-o.T o.a)*delay o C ≤ a
  avoids : Balanced (driftRate b C) (State.chart o 0)

namespace Entry
variable (e : Entry o a b C)
include e

theorem initial (ht : o.a ≤ t) (hu : t-o.a ≤ delay o C) :
    b ≤ o.n t := by
  have hc := (o.hpos le_rfl).trans_le e.bound
  have hv : C*(t-o.a) ≤ o.T o.a/2 := by
    rw [delay,le_div_iff₀ (by positivity)] at hu
    linarith
  have hd := mul_le_mul_of_nonneg_left hu (exp_pos (-o.T o.a)).le
  have hp : a ≤ o.p t := by
    linarith only [lower e.node e.bound ht hv,e.small,e.forward,hd]
  have hn := o.npos ht
  have hh := (o.h_le le_rfl ht).trans e.bound
  have he := o.constraint ht
  unfold Orbit.e at he
  apply le_of_mul_le_mul_left _ (show 0 < 4*C by positivity)
  linarith only [e.chosen,pow_le_pow_left₀ e.minimum.le hp 2,sq_nonneg (o.j t),o.φpos ht,he,
    sq_nonneg (o.n t),mul_le_mul_of_nonneg_right hh hn.le]

theorem progress (ht : o.a+delay o C ≤ t) :
    driftRate b C * o.T t ≤ (o.T t-o.T o.a)/2 := by
  have hc := (o.hpos le_rfl).trans_le e.bound
  have hb := e.density
  have hu : o.a ≤ o.a+delay o C :=
    le_add_of_nonneg_right (div_nonneg e.late (by positivity))
  have hd := deriv_compare (f := fun s => b*s) (g := o.T) hu (by
    intro s hs
    exact ⟨_,_,(hasDerivAt_id' s).const_mul b,o.dT hs.1,
      by rw [mul_one]; exact e.initial hs.1 (by linarith only [hs.2])⟩)
  have he : b*delay o C ≤ o.T t-o.T o.a :=
    by linarith only [hd,o.T_le hu ht]
  rw [delay,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  rw [driftRate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) two_pos]
  linarith

theorem slow (ht : o.a ≤ t) : b*exp (-(o.T t-o.T o.a)/2) ≤ o.n t := by
  rcases le_total t (o.a+delay o C) with hu|hu
  · exact (mul_le_of_le_one_right e.density.le
      (exp_le_one_iff.mpr (by linarith [o.T_le le_rfl ht]))).trans
        (e.initial ht (by linarith))
  have he := e.avoids t (e.start.ge.trans ht)
  rw [path e.start rfl (e.start.ge.trans ht),chart_n ht] at he
  apply le_trans (mul_le_of_le_one_left (exp_pos _).le e.unit)
  refine le_trans (exp_le_exp.mpr ?_) he
  change -(o.T t-o.T o.a)/2 ≤ -driftRate b C * o.T t
  linarith only [e.progress hu]

end Entry

end
end Tidal.LongWave
