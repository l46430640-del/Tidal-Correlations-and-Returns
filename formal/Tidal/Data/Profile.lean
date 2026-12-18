import Tidal.Frame.Coframe
import Tidal.Timing.Events
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology Real
namespace Tidal.Data
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! One fixed smooth profile in the lower semicircle. Division by
sin is harmless: the derivative vanishes on an open neighborhood
of every zero, independently of the perturbation parameter. -/

def bump (r x : ℝ) := smoothTransition ((-sin x-r)/r)
def slope (r x : ℝ) := deriv (bump r) x / sin x
def density (l r ε x : ℝ) := exp (l+ε*bump r x)
def cross (R p l r ε x : ℝ) := 2*R*ε*density l r ε x*slope r x/p

variable {r x : ℝ}

theorem bump_smooth (r : ℝ) : ContDiff ℝ ∞ (bump r) := by
  unfold bump
  fun_prop

theorem bump_periodic (r : ℝ) : Function.Periodic (bump r) (2*π) :=
  fun x => by simp [bump,sin_add_two_pi]

theorem slope_periodic (r : ℝ) : Function.Periodic (slope r) (2*π) := by
  intro x
  unfold slope
  rw [sin_add_two_pi,← deriv_comp_add_const]
  simp_rw [bump_periodic r _]

theorem off (hr : 0 < r) (hx : -r < sin x) : bump r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_sin.continuousAt.eventually (lt_mem_nhds hx)] with u hu
  apply smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [show -r < sin u from hu]) hr.le

theorem on_plateau (hr : 0 < r) (hx : sin x < -2*r) : bump r =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_sin.continuousAt.eventually (gt_mem_nhds hx)] with u hu
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ hr]
  linarith [show sin u < -2*r from hu]

theorem flat {a : ℝ} (hh : bump r =ᶠ[𝓝 x] fun _ => a) : slope r x = 0 := by
  simp [slope,hh.deriv_eq]

theorem slope_smooth (hr : 0 < r) : ContDiff ℝ ∞ (slope r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : sin x = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hx : -r < sin x := by linarith
    filter_upwards [continuous_sin.continuousAt.eventually (lt_mem_nhds hx)] with u hu
    exact flat (off hr hu)
  · exact (contDiff_infty_iff_deriv.mp (bump_smooth r)).2.contDiffAt.div
      contDiff_sin.contDiffAt h

theorem density_pos (l r ε x : ℝ) : 0 < density l r ε x := exp_pos _

@[fun_prop]
theorem smooth_density (l r : ℝ) : ContDiff ℝ ∞ (fun a : ℝ × ℝ => density l r a.1 a.2) := by
  unfold density
  have := bump_smooth r
  fun_prop

theorem smooth_cross (hr : 0 < r) (R p l : ℝ) :
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => cross R p l r a.1 a.2) := by
  have := slope_smooth hr
  have := smooth_density l r
  unfold cross
  fun_prop

theorem density_periodic (l r ε : ℝ) : Function.Periodic (density l r ε) (2*π) :=
  fun x => by simp only [density,bump_periodic r _]

theorem cross_periodic (R p l r ε : ℝ) : Function.Periodic (cross R p l r ε) (2*π) :=
  fun x => by simp only [cross,density_periodic l r ε _,slope_periodic r _]

theorem ddensity (l r ε x : ℝ) :
    HasDerivAt (density l r ε) (ε*density l r ε x*deriv (bump r) x) x := by
  have h := ((contDiff_infty_iff_deriv.mp (bump_smooth r)).1 x).hasDerivAt
  convert! ((h.const_mul ε).const_add l).exp using 1
  unfold density
  ring

theorem product (hr : 0 < r) {p : ℝ} (hp : p ≠ 0) (R l ε x : ℝ) :
    p*sin x*cross R p l r ε x = 2*R*deriv (density l r ε) x := by
  rw [(ddensity ..).deriv]
  unfold cross slope
  by_cases h : sin x = 0
  · have hd := (off hr (show -r < sin x by linarith)).deriv_eq
    simp [hd,h]
  field_simp

end
end Tidal.Data
