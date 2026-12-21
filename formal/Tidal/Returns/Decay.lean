import Tidal.Returns.Growth
import Tidal.Landing.Cuts
import Tidal.Selection.Borel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Landing (clock)

def virialShift (x : State) := log (R x+2*h x)+2
def virialAt (x : State) := (x 0+virialShift x)*h x - x 1*x 2/2 +
  n x*((log (4*h x)+x 3-x 4)/2+1/2)

/-- The reference value can be taken before or after the observation. -/
def decayConstant (κ : ℝ) (x : State) :=
  max (2*virialAt x+|1+κ-virialShift x| * h x) (exp (2*(x 0+κ))*h x)

theorem virial_from (hb : o.a ≤ b) (ht : b ≤ t) :
    (o.T t+virialShift (chart o b))*o.h t ≤ 2*virialAt (chart o b) := by
  have ha : 0 < o.e b := (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos hb))).mp (o.amp_pos hb)
  let w : Orbit := { o with a := b, flow := fun u hu => o.flow u (hb.trans hu), active := ha }
  rw [virialAt,virialShift,Flux.chart_h hb,Flux.chart_n hb,
    show R (chart o b) = o.R b from o.area_eq hb]
  exact w.virial ht

theorem decay (hb : o.a ≤ b) (ht : o.a ≤ t) (hT : 0 ≤ clock o κ t) :
    (1+clock o κ t)*o.h t ≤ decayConstant κ (chart o b) := by
  rcases le_total b t with hbt|htb
  · apply le_max_of_le_left
    rw [Flux.chart_h hb]
    have he := virial_from hb hbt
    unfold clock
    linarith only [he,mul_le_mul_of_nonneg_right (le_abs_self (1+κ-virialShift (chart o b)))
      (o.hpos ht).le,mul_le_mul_of_nonneg_left (o.h_le hb hbt)
      (abs_nonneg (1+κ-virialShift (chart o b)))]
  apply le_max_of_le_right
  have hd : weighted (chart o t) ≤ weighted (chart o b) := by
    apply increasing (f := weighted ∘ chart o) (a := t) (b := b) _ (left_mem_Icc.mpr htb)
      (right_mem_Icc.mpr htb) htb
    intro u hu
    have : 0 < φ (chart o u) := exp_pos _
    exact ⟨_,derivative (chart_deriv o (ht.trans hu.1)),by positivity⟩
  unfold weighted at hd
  rw [Flux.chart_h ht] at hd
  have hv : 1+clock o κ t ≤ exp (2*clock o κ t) := by
    linarith only [hT,add_one_le_exp (2*clock o κ t)]
  apply (mul_le_mul_of_nonneg_right hv (o.hpos ht).le).trans
  change exp (2*(chart o t 0+κ))*_ ≤ _
  rw [mul_add,exp_add,mul_add,exp_add,mul_right_comm, mul_right_comm _ (exp _) (h _)]
  exact mul_le_mul_of_nonneg_right hd (exp_pos _).le

theorem continuous_decay : Continuous (fun p : ℝ × State => decayConstant p.1 p.2) := by
  have hh := Selection.cont_h
  have hn := Selection.cont_n
  have hs : Continuous virialShift := by
    have : ∀ y : State, R y+2*h y ≠ 0 := fun y =>
      (add_pos (exp_pos _) (mul_pos two_pos (hpos y))).ne'
    exact (((continuous_apply 0).neg.rexp.add (continuous_const.mul hh)).log this).add
      continuous_const
  have hv : Continuous virialAt := by
    have hl := (continuous_const.mul hh).log (show ∀ y, 4*h y ≠ 0 from fun y =>
      (mul_pos (by norm_num) (hpos y)).ne')
    unfold virialAt
    fun_prop
  unfold decayConstant
  fun_prop

/-- Uniform across arbitrary compact sets in the initial logarithmic coordinates,
including a varying spatial period. This also covers the part of the solution
at nonnegative area time before the reference slice. -/
theorem compact_decay {S : Set (ℝ × State)} (hS : IsCompact S) :
    ∃ C > (0 : ℝ), ∀ (o : Orbit) (κ b t : ℝ), o.a ≤ b → (κ,chart o b) ∈ S →
      o.a ≤ t → 0 ≤ clock o κ t → o.h t ≤ C/(1+clock o κ t) := by
  obtain ⟨C,hC⟩ := (hS.image continuous_decay).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right ..),fun o κ b t hb hx ht hT => ?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (decay hb ht hT).trans (le_max_of_le_left (hC ⟨_,hx,rfl⟩))

end
end Tidal.Returns
