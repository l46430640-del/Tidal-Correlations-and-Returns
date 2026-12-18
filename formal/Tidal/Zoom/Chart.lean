import Tidal.Zoom.Model

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Axis

/-! The local chart. Remove the shift on the central slice,
not just at its central point. The Jacobian written below includes
the common homothety of the metric. -/

structure Chart where
  o : Orbit
  c : ℝ
  t : ℝ
  θ : ℝ

namespace Chart
variable (d : Chart)

def H := d.o.h d.t
def R := d.o.R d.t
def L := lapse d.o d.t d.θ
def clock (u : ℝ) := d.t+u/d.H
def angle (x : ℝ) := d.θ+d.R/d.H*x
def domain := {u | d.o.a < d.clock u}
def profile (θ : ℝ) (i : Axis) : Frame.Vector :=
  match i with
  | B =>
      let b := base d.o d.t d.θ
      ⟨0,-A₁ d.o d.c d.t θ/b,-A₂ d.o d.t/b,1/b⟩
  | _ => dual d.o d.c d.t d.θ i

theorem profile_base (i : Axis) :
    d.profile d.θ i = dual d.o d.c d.t d.θ i := by cases i <;> rfl

def form (u x : ℝ) : Columns :=
  fun i => values d.o d.c (d.clock u) (d.angle x) (d.profile (d.angle x) i)

def field (u x : ℝ) : Polar :=
  let p := pose d.o (d.clock u) (d.angle x)
  ⟨p.n/d.H,p.H/d.H,p.D/d.H,p.P/d.H,p.J/d.H,p.C/d.H,p.h,p.ζ⟩

def rho (u : ℝ) := d.R/d.o.R (d.clock u)
def drift (u : ℝ) :=
  (waveA d.o (d.clock u)-waveA d.o d.t)/(d.H*√(d.o.φ (d.clock u)))

def chart (u x : ℝ) := pack (d.field u x) (d.rho u) (d.drift u) (d.form u x)

@[simp] theorem clock_zero : d.clock 0 = d.t := by simp [clock]
@[simp] theorem angle_zero : d.angle 0 = d.θ := by simp [angle]

theorem center_eq (ht : d.o.a ≤ d.t) :
    d.chart 0 0 = center (d.field 0 0) := by
  have hr : d.rho 0 = 1 := by rw [rho,clock_zero,R,div_self (d.o.rpos ht).ne']
  have hb : d.drift 0 = 0 := by simp [drift]
  have he : d.form 0 0 = unit := by
    funext i j
    rw [form,clock_zero,angle_zero,profile_base]
    exact coframe ht d.c d.θ i j
  rw [chart,center,hr,hb,he]

theorem open_domain : IsOpen d.domain :=
  isOpen_lt continuous_const (show Continuous d.clock by unfold clock; fun_prop)

theorem active {u : ℝ} (h : u ∈ d.domain) : d.o.a ≤ d.clock u := le_of_lt h

theorem dc (u : ℝ) : HasDerivAt d.clock (1/d.H) u :=
  ((hasDerivAt_id' u).div_const d.H).const_add d.t

theorem dx (x : ℝ) : HasDerivAt d.angle (d.R/d.H) x := by
  simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul (d.R/d.H)).const_add d.θ

end Chart

end
end Tidal.Zoom
