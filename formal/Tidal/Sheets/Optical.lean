import Tidal.Causal.Extent
import Tidal.Counting.Record

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! In optical time even a nonsmooth causal path is one-Lipschitz.
Two of its points can be joined by a smooth test path of constant
optical speed. This avoids taking a derivative at a crossing. -/

open Causal (radius radialSpeed)

variable {o : Orbit} {C t u A B δ x y v : ℝ}

def light (o : Orbit) := radius o (o.T o.a)
def epoch (o : Orbit) (t : ℝ) := light o (o.T t)
def line (o : Orbit) (t x v u : ℝ) := x + v*(epoch o u - epoch o t)

theorem light_difference (o : Orbit) (A B : ℝ) :
    light o B - light o A = radius o A B := by
  rw [sub_eq_iff_eq_add',eq_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((Causal.continuous_speed o).intervalIntegrable _ _)
    ((Causal.continuous_speed o).intervalIntegrable _ _)

theorem dlight (o : Orbit) (A : ℝ) : HasDerivAt (light o) (radialSpeed o A) A :=
  Causal.dradius ..

theorem strict_light (o : Orbit) : StrictMono (light o) :=
  strictMono_of_deriv_pos fun A => (Causal.positive o A).trans_eq (dlight o A).deriv.symm

theorem strict_epoch (o : Orbit) : StrictMonoOn (epoch o) (Ici o.a) :=
  fun _ ht _ hu h => strict_light o (o.T_strict ht hu h)

theorem depoch (ht : o.a ≤ t) : HasDerivAt (epoch o) (o.R t) t := by
  have h := (dlight o _).comp t (o.dT ht)
  rwa [Causal.at_area ht,div_mul_cancel₀ _ (o.npos ht).ne'] at h

theorem epoch_bounds (h : Tail o C) (ht : o.a ≤ t) :
    epoch o t ∈ Icc 0 (budget o o.a) := by
  have hu := o.T_le le_rfl ht
  constructor
  · simpa [epoch,light,radius] using (strict_light o).monotone hu
  rw [epoch,light,Causal.truncated h le_rfl hu]
  exact (sub_le_self _ (MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun T _ => (Causal.positive o T).le))).trans (Causal.horizon_bound h le_rfl)

theorem dline (ht : o.a ≤ u) (t x v : ℝ) :
    HasDerivAt (line o t x v) (o.R u*v) u := by
  rw [mul_comm]
  exact (((depoch ht).sub_const _).const_mul _).const_add _

@[simp] theorem line_origin (o : Orbit) (t x v : ℝ) : line o t x v t = x := by simp [line]

theorem close (h : Tail o C) (ht : o.a ≤ t) (hu : o.a ≤ u) (x : ℝ) (hv : |v| ≤ 1) :
    |sin x| - |sin (line o t x v u)| ≤ budget o o.a := by
  refine (abs_sub_abs_le_abs_sub ..).trans ((abs_sin_sub_sin_le ..).trans ?_)
  rw [abs_sub_comm,line,add_sub_cancel_left,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hv).trans ?_
  have ha := epoch_bounds h ht
  have hb := epoch_bounds h hu
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.1,hb.2],by linarith [hb.1,ha.2]⟩

theorem join (h : |x-y| ≤ |epoch o u-epoch o t|) :
    ∃ v, |v| ≤ 1 ∧ line o t x v u = y := by
  by_cases he : x = y
  · exact ⟨0,by simp,by simp [line,he]⟩
  have hp := (abs_pos.mpr (sub_ne_zero.mpr he)).trans_le h
  exact ⟨(y-x)/(epoch o u-epoch o t),by
    rw [abs_div,abs_sub_comm y,div_le_one hp]; exact h,by
    rw [line,div_mul_cancel₀ _ (abs_pos.mp hp),add_sub_cancel]⟩

end
end Tidal.Sheets
