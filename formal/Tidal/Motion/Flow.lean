import Tidal.Motion.Parameter

open Set Filter Topology Real
namespace Tidal.Motion
noncomputable section
open Tidal.Frame Particle Tidal.Vacuum Weaver
open scoped Classical ContDiff

open Axis
abbrev State := Fin 8 → ℝ

def encode (T ξ η θ τ : ℝ) (v : Velocity) : State := ![T,ξ,η,θ,τ,v.x,v.y,v.b]

def place (w : State) := radius (w 0, w 3)
def energy (w : State) := √(1+(w 5)^2+(w 6)^2+(w 7)^2)
def speed (w : State) : Velocity := ⟨energy w,w 5,w 6,w 7⟩

theorem place_pos (w : State) : 0 < (place w).1 := radius_pos _
theorem energy_pos (w : State) : 0 < energy w := by unfold energy; positivity

@[simp] theorem decode {v : Velocity} (hv : v.unit) (T ξ η θ τ : ℝ) :
    speed (encode T ξ η θ τ v) = v := by
  simp [speed,energy,encode,← hv.2,sqrt_sq hv.1.le]

/-- Derivatives with respect to log inverse area. The mass shell permits
a smooth right side on the entire eight dimensional state space. -/
def vector (g : Weaver.Metric) (p : Point) (v : Velocity) : State :=
  let d := N g p/v.G
  let b := d*v.b/Bx g p
  let a := acceleration (rates g p) v
  ![1,d*v.x/U g p - g.A p*(d*v.y/V g p) - g.G p*b,
    d*v.y/V g p - g.H p*b,b,d,a Axis.X/v.G,a Y/v.G,a B/v.G]

def field (g : Weaver.Metric) (w : State) := vector g (place w) (speed w)

variable {g : Weaver.Metric}

theorem smooth_energy : ContDiff ℝ ∞ energy := by
  unfold energy
  exact ContDiff.sqrt (by fun_prop) fun _ => by positivity

theorem smooth_place : ContDiff ℝ ∞ place :=
  radius_smooth.comp (f := fun w : State => (w 0,w 3)) (by fun_prop)

theorem smooth (s : Cylinder g) : ContDiff ℝ 1 (field g) := by
  refine ContDiff.of_le (n := ∞) ?_ (by simp)
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  have hp := place_pos w
  have h₁ := smooth_place.contDiffAt (x := w)
  have h₂ := smooth_energy.contDiffAt (x := w)
  have h₃ := (s.U.smooth hp).comp w h₁
  have h₄ := (s.A.smooth hp).comp w h₁
  have h₅ := (s.G.smooth hp).comp w h₁
  have h₆ := (s.H.smooth hp).comp w h₁
  have h₇ := (s.β.smooth hp).comp w h₁
  have h₈ := (s.smooth_m hp).comp w h₁
  have hN : ContDiffAt ℝ ∞ (fun u => N g (place u)) w :=
    (h₁.fst.mul h₇.exp).mul h₃.neg.exp
  have hB : ContDiffAt ℝ ∞ (fun u => Bx g (place u)) w :=
    hN.div (h₁.fst.mul h₈) (mul_pos hp (s.mpos hp)).ne'
  have hU : ContDiffAt ℝ ∞ (fun u => U g (place u)) w := h₃.exp
  have hV : ContDiffAt ℝ ∞ (fun u => V g (place u)) w := h₁.fst.mul h₃.neg.exp
  have hw := (s.smooth_w hp).comp w h₁
  have hu := (s.smooth_u hp).comp w h₁
  have hy := (s.smooth_y hp).comp w h₁
  have hz := (s.smooth_z hp).comp w h₁
  have hd := (s.smooth_D hp).comp w h₁
  simp only [Function.comp_def] at h₄ h₅ h₆ hw hu hy hz hd
  have he := (energy_pos w).ne'
  have hb := (Bpos s hp).ne'
  have hx := (Upos g (place w)).ne'
  have hv := (Vpos g hp).ne'
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;>
    simp [field,vector,speed,accel_x,accel_y,accel_b,rates,tr,form] <;> fun_prop

end
end Tidal.Motion
