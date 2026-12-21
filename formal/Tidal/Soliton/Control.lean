import Tidal.Soliton.Parameters

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Soliton
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {s : Scale α} {R : Submodule ℝ X} {e : X} {i : Bool} {a b : α → ℝ}
variable {p : Parameters α X}

namespace Good
variable (q : Good B.base R p) (hT : Bounds.Bounded B.scale Prod.snd)
include q

theorem density : Control B R (fun z x => Complex.exp (-p.l z.1 x)) :=
  Control.base q.invn

include hT

theorem incoming : Control B R p.incoming :=
  (Control.base q.H).sub ((Control.base q.r).mul (Control.time hT))

theorem line (i : Bool) : Control B R (p.line i) :=
  (Control.base q.d).add ((Control.base (q.drift i)).mul (Control.time hT))

theorem phase : Control B R p.phase :=
  (Control.base q.ell).sub (q.incoming hT)

theorem height : Control B R p.height :=
  (Control.base q.ell).add (roof_control (q.phase hT))

theorem speed : Control B R p.speed :=
  (Control.base q.r).mul (tilt_control (q.phase hT))

theorem displacement : Control B R p.displacement :=
  (Control.base q.width).mul ((q.speed hT).add (Control.base q.r))

theorem twist (i : Bool) : Control B R (p.twist i) := by
  have hi : Control B R (fun _ _ => Leg.flag i) := .const (by cases i <;> simp [Leg.flag])
  exact (q.line hT i).add ((hi.mul ((q.height hT).sub (q.incoming hT))).div
    (c := 2) (by simp))

theorem length : Control B R (fun z x => Complex.exp (-2 * p.height z x)) := by
  refine ⟨((Regular.const (c := -2) (by simp)).mul (q.height hT).reg).exp,?_⟩
  have he := Control.base (B := B) q.size_ell
  apply he.size.mono
  filter_upwards [thin (q.phase hT)] with z hz
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp]
  have hr := (abs_nonneg _).trans hz.roof_lower
  simp only [Parameters.height,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.re_ofNat,Complex.im_ofNat,neg_zero,zero_mul,sub_zero]
  linarith

theorem flux : Control B R p.flux :=
  ((q.length hT).mul (q.density (B := B))).mul (Control.base q.j)

theorem profile [FiniteDimensional ℂ X] (he : e ∈ R) (i : Bool) (j : Slot) :
    Control B R (fun z x => p.profile i e z x j) := by
  cases j with
  | f => exact q.height hT
  | w => exact q.speed hT
  | d => exact q.twist hT i
  | l => exact Control.base q.l
  | m => exact Control.base q.j
  | s => exact (q.height hT).spatial he
  | p => exact (Control.base q.o).add ((q.displacement hT).spatial he)

end Good

end
end Tidal.Soliton
