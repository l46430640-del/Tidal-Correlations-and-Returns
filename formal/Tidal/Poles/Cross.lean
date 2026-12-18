import Tidal.Poles.Normal
import Tidal.Matrix.Dual

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

open Residue

/-! At a north-pole passage the first jet is real.
The formulas retain the R^2 contribution even when R is tiny. -/

variable {F : Type} [Field F] [CharZero F]

def q0 (H p R : F) := 4*H^2+6*H*p+2*p^2+4*R^2
def d0 (H n p R : F) := 4*(p*(H+p)^2+R^2*(2*n+p))
def defect (H n p R : F) :=
  (H^2-p^2)*((8*H+6*p)*n-p^2)+R^2*(8*H*n-12*n^2-p^2)

def cross (H n D p R : F) : Input (D₁ F) :=
  ⟨⟨n,-D^2/2⟩,⟨H,0⟩,⟨D,D*(2*n-H)⟩,⟨p,0⟩,⟨0,p*R⟩,⟨R,-n*R⟩,⟨-1,0⟩⟩

theorem cross_quad {H n D p : F} (R : F) (he : 4*n*(H-n) = p^2+D^2) :
    quad (cross H n D p R) =
      ⟨p^2*q0 H p R,6*R^2*p^2*(p-2*n)⟩ := by
  apply QuadraticAlgebra.ext <;>
    simp [cross,quad,I,minor,pencil,q0,dre,dimag,pow_two]
  · linear_combination -p^2*he
  ring

theorem cross_cubic {H n D p : F} (R : F) (he : 4*n*(H-n) = p^2+D^2) :
    cubic (cross H n D p R) =
      ⟨p^3*d0 H n p R,12*R^2*p^3*(p^2-2*H*n)⟩ := by
  apply QuadraticAlgebra.ext <;>
    simp [cross,cubic,J,minor,pencil,d0,dre,dimag,pow_two]
  · linear_combination 2*(H+p)*p^3*he
  linear_combination 6*R^2*p^3*he

omit [CharZero F] in
theorem rate_factor (H n p R : F) :
    2*(12*R^2*p^3*(p^2-2*H*n))*(p^2*q0 H p R)-
    3*(p^3*d0 H n p R)*(6*R^2*p^2*(p-2*n)) = -24*R^2*p^5*defect H n p R := by
  unfold q0 d0 defect
  ring

variable {o : Orbit} {t : ℝ}

theorem cross_jet (hz : o.s t = 0) :
    Tides.jet (pose o t 0) 0 =
    cross (o.h t:ℂ) (o.n t) (√(o.φ t)) (o.p t) (o.R t) := by
  have hj := (Rigidity.vanish hz).1
  simp [Tides.jet,cross,pose,Polar.flow,Tides.phase,omega,hj,(Rigidity.north _).1,
    (Rigidity.north _).2,hz]
  apply Complex.ext <;> simp

theorem at_zero (ht : o.a ≤ t) (hz : o.s t = 0) :
    let r := pose o t 0
    let H := o.h t
    let n := o.n t
    let p := o.p t
    let R := o.R t
    quad (data r) = ↑(p^2*q0 H p R) ∧ cubic (data r) = ↑(p^3*d0 H n p R) ∧
      Tides.velocity r 0 = ↑(27*(p^3*d0 H n p R)*(-24*R^2*p^5*defect H n p R)/
        (4*(p^2*q0 H p R)^4) : ℝ) := by
  have he : 4*(o.n t:ℂ)*(o.h t-o.n t) = (o.p t:ℂ)^2+(↑(√(o.φ t)):ℂ)^2 := by
    norm_cast
    rw [sq_sqrt (o.φpos ht).le,o.constraint ht,(Rigidity.vanish hz).2.2]
  dsimp only
  rw [Tides.velocity,Pencil.rate,← quad_val _ 0,← cubic_val _ 0,cross_jet hz,
    cross_quad _ he,cross_cubic _ he,rate_factor]
  simp only [q0,d0,defect]
  push_cast
  exact ⟨rfl,rfl,rfl⟩

end
end Tidal.Poles
