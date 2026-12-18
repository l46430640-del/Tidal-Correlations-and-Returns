import Tidal.Flux.Twist
import Tidal.Pulse.Change

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! On a fiber of fixed (A,p,log phi), the logarithmic slope
of the incoming reading is monotone on the entire real line.
This controls a secant even when the good set has gaps. -/

def r (u : Base) (l : ℝ) := reading (Selection.datum u l)

def force (u : Base) (l : ℝ) := let x := Selection.datum u l
  State.h x-2*n x

def slope (u : Base) (l : ℝ) :=
  force u l / gap (Selection.datum u l)

variable {l m : ℝ} {u : Base}

theorem derivative (u : Base) (l : ℝ) :
    HasDerivAt (r u) (r u l * slope u l) l := by
  have h := dreading (x := Selection.datum u l) rfl
  rw [slope,← mul_div_assoc]
  exact h

theorem r_mem (h : u 1 ≠ 0) (l : ℝ) : r u l ∈ Ioo (0:ℝ) 1 :=
  (reading_eq (x := Selection.datum u l) rfl (abs_pos.mpr h)).1

theorem log_derivative (h : u 1 ≠ 0) (l : ℝ) :
    HasDerivAt (fun t => log (r u t)) (slope u l) l := by
  have hp := (r_mem h l).1
  simpa only [mul_div_cancel_left₀ _ hp.ne'] using (derivative u l).log hp.ne'

theorem slope_le (u : Base) (l : ℝ) : |slope u l| < 1 := by
  have h := gap_strict (x := Selection.datum u l) rfl
  have hp := (abs_nonneg _).trans_lt h
  rwa [slope,abs_div,abs_of_pos hp,div_lt_one hp]

theorem force_anti (u : Base) : Antitone (force u) := by
  intro a b hab
  have h : 0 < exp a := exp_pos _
  have hm := exp_le_exp.mpr hab
  simp [force,Selection.datum_eq,State.h,n,j,φ]
  have hd := div_le_div_of_nonneg_left
    (show 0 ≤ (u 1)^2+exp (u 2) by positivity) (show 0 < 4*exp a by positivity)
      (show 4*exp a ≤ 4*exp b by linarith)
  linarith

theorem slope_anti (u : Base) : Antitone (slope u) := by
  intro a b hab
  have hf := force_anti u hab
  have hd (t : ℝ) : gap (Selection.datum u t) =
      √(force u t ^ 2 + exp (u 2)) := by
    rw [show force u t^2 + exp (u 2) = _ from
      (gap_sq (x := Selection.datum u t) rfl).2.1.symm]
    exact (sqrt_sq (sqrt_nonneg _)).symm
  let f := fun x : ℝ => x/√(x^2+exp (u 2))
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun x => exp (u 2)/(√(x^2+exp (u 2)))^3)
    · intro x
      have hp : 0 < x^2 + exp (u 2) := by positivity
      have he := sq_sqrt hp.le
      convert! (hasDerivAt_id' x).div
        ((((hasDerivAt_id' x).pow 2).add_const (exp (u 2))).sqrt hp.ne')
        (sqrt_pos.mpr hp).ne' using 1
      simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      field_simp
      linarith
    · exact fun _ => by positivity
  rw [slope,slope,hd,hd]
  exact hm hf

end
end Tidal.Section
