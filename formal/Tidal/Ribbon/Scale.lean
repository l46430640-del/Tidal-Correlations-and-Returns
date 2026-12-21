import Tidal.HorizonGap.Estimate
import Tidal.Areal.Flow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
abbrev Datum := Fin 3 → ℝ
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}

def launch (T : ℝ) (D : Datum) : State := ![T,0,D 0,log (D 1),D 2]

def shift (s : ℝ) (x : State) : State :=
  ![x 0+s,x 1,exp (-s)*x 2,x 3-s,x 4-2*s]

theorem lapse (s : ℝ) (x : State) : State.n (shift s x) = exp (-s)*State.n x := by
  simp [State.n,shift,sub_eq_add_neg,exp_add,mul_comm]

theorem area (s : ℝ) (x : State) : State.R (shift s x) = exp (-s)*State.R x := by
  simp [State.R,shift,exp_add,mul_comm]

theorem twist (s : ℝ) (x : State) : State.φ (shift s x) = exp (-s)^2*State.φ x := by
  change exp (x 4-2*s) = exp (-s)^2 * exp (x 4)
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem energy (s : ℝ) (x : State) : State.h (shift s x) = exp (-s)*State.h x := by
  have hn : 0 < State.n x := exp_pos _
  rw [State.h,lapse,twist,State.j,area]
  change exp (-s)*State.n x+((exp (-s)*x 2)^2+(_*sinh (x 1))^2+_)/_ = _
  rw [State.h,State.j]
  field_simp

theorem change {f : ℝ → State} (s : ℝ) (h : HasDerivAt f (State.field (f t)) t) :
    HasDerivAt (fun u => shift s (f u)) ((exp (-s))⁻¹ • State.field (shift s (f t))) t := by
  have hd := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  have hn : 0 < State.n (f t) := exp_pos _
  intro i
  fin_cases i
  · apply ((hd 0).add_const s).congr_deriv
    simp [State.field,lapse]
  · apply (hd 1).congr_deriv
    simp [State.field,shift]
  · apply ((hd 2).const_mul _).congr_deriv
    simp [State.field,area,show shift s (f t) 1 = f t 1 by rfl]
    field_simp
  · apply ((hd 3).sub_const s).congr_deriv
    simp [State.field,lapse,twist]
    field_simp
  apply ((hd 4).sub_const (2*s)).congr_deriv
  simp [State.field,lapse,energy]
  field_simp

theorem action (s : ℝ) (ht : 0 ≤ t) (x : State) :
    flow t (shift s x) = shift s (flow (exp (-s)*t) x) := by
  refine State.unique (f := fun t => flow t (shift s x))
    (g := fun t => shift s (flow (exp (-s)*t) x)) (flow_zero _) (by simp)
    (fun _ hu => dflow _ hu) ?_ (mem_Ici.mpr ht)
  intro u hu
  have he := change s (dflow x (mul_nonneg (exp_pos (-s)).le hu))
  apply (he.scomp u ((hasDerivAt_id' u).const_mul (exp (-s)))).congr_deriv
  simp [smul_smul]

theorem original (hs : 0 ≤ s) (hd : δ ≤ 1) (h : Balanced δ (shift s x)) : Balanced δ x := by
  intro t ht
  have hh := h (t/exp (-s)) (by positivity)
  rw [action _ (by positivity),mul_div_cancel₀ _ (exp_pos _).ne',lapse] at hh
  apply le_of_mul_le_mul_left _ (exp_pos (-s))
  rw [← exp_add]
  exact le_trans (exp_le_exp.mpr (show -s + -δ*flow t x 0 ≤ -δ*(flow t x 0+s)
    by nlinarith)) hh

end
end Tidal.Ribbon
