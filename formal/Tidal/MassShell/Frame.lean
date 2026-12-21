import Tidal.Zoom.Fields
import Tidal.Photon.Scale
import Tidal.Transport.Gauge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MassShell
noncomputable section
open scoped NNReal

open Weaver (Point)
open Real Geometry Replica Tidal.Frame Frame.Axis
open Pilot (Plane)
open Scattering (Space)
open Photon (alive)
open Optical (Travel)
open Transport (Radial)
open Particle (Velocity acceleration)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {a b l t T : ℝ} {z : Space}

abbrev Four := Axis → ℝ
abbrev State := ℝ × Plane × Four

def past (a : ℝ) (v : Four) := 0 < v O ∧ Frame.inner v v = -(a^2)
def velocity (v : Four) : Velocity := ⟨v O,v X,v Y,v B⟩

@[simp] theorem at_axis (v : Four) (i : Axis) : (velocity v).atAxis i = v i := by
  cases i <;> rfl

def data (s : Model) (T : ℝ) (w : State) : Space :=
  let p : Point := (T,w.1)
  let m := s.U p * w.2.2 X
  let k := s.V p * w.2.2 Y + s.g.q p*m
  ((![m,k], ![w.1,s.Bx p*w.2.2 B + Marked.pairing ![m,k] (Transport.current s T w.1)]),w.2.1)

def enter (s : Model) (a T : ℝ) (z : Space) : State :=
  let p : Point := (T,z.1.2 0)
  let μ := z.1.1
  let v := μ 0/s.U p
  let w := (μ 1-s.g.q p*μ 0)/s.V p
  let h := (z.1.2 1-Marked.pairing μ (Transport.current s T (z.1.2 0)))/s.Bx p
  (z.1.2 0,z.2,fun i => match i with
    | O => √(a^2+v^2+w^2+h^2)
    | X => v
    | Y => w
    | B => h)

theorem data_enter (s : Model) (a T : ℝ) (z : Space) :
    data s T (enter s a T z) = z := by
  have hu := (s.Upos (T,z.1.2 0)).ne'
  have hv := (s.Vpos (T,z.1.2 0)).ne'
  have hb := (s.Bpos (T,z.1.2 0)).ne'
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  all_goals ext i; fin_cases i <;>
    simp [data,enter,mul_div_cancel₀ _ hu,mul_div_cancel₀ _ hv,mul_div_cancel₀ _ hb,
      Marked.pairing]

theorem enter_data (s : Model) (T : ℝ) {w : State} (hv : past a w.2.2) :
    enter s a T (data s T w) = w := by
  have hu := (s.Upos (T,w.1)).ne'
  have hy := (s.Vpos (T,w.1)).ne'
  have hb := (s.Bpos (T,w.1)).ne'
  have he : a^2+(w.2.2 X)^2+(w.2.2 Y)^2+(w.2.2 B)^2 = (w.2.2 O)^2 := by
    have hi := hv.2
    unfold Frame.inner at hi
    linarith only [hi]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext i
  cases i <;> simp [data,enter,mul_div_cancel_left₀ _ hu,mul_div_cancel_left₀ _ hy,
    mul_div_cancel_left₀ _ hb,he,sqrt_sq hv.1.le]

end
end Tidal.MassShell
