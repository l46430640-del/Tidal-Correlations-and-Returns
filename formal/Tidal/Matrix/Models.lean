import Tidal.Matrix.Affine

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! Two exact reductions over commutative rings, hence also for
first-order jets. The outer reduction uses the transported scalar. -/

variable {F : Type} [CommRing F] {n H D P L t a b : F}

theorem central (he : 4*n*(H-n) = P^2+D^2)
    (hs : a+b = 1) (hp : 4*H^2*a*b = P^2) (t : F) :
    let r : Input F := ⟨n,H,D,P,0,0,t⟩
    let v := P^2*t-2*H*P*b
    let w := P^2*t-2*H*P*a
    quad r = v^2+v*w+w^2 ∧ cubic r = -(v+w)*v*w := by
  let m := pencil (⟨n,H,D,P,0,0,t⟩ : Input F)
  let v := P^2*t-2*H*P*b
  let w := P^2*t-2*H*P*a
  have hx : m.xx = -(v+w) := by
    simp only [m,pencil,v,w]
    linear_combination -2*H*P*hs
  have hm : minor m = v*w := by
    simp only [m,pencil,minor,v,w]
    linear_combination P^2*he + 2*P^3*t*H*hs - P^2*hp
  change I m = v^2+v*w+w^2 ∧ J m = -(v+w)*v*w
  have hy : m.xy = 0 := by simp [m,pencil]
  have hz : m.xb = 0 := by simp [m,pencil]
  rw [I,J,hx,hm,hy,hz]
  constructor <;> ring

def transported (H P L n : F) := 2*(H-P)*(P^2+L^2)-2*n*L^2

theorem outer (he : 4*n*(H-n) = P^2+L^2+D^2) (ht : t = 1 ∨ t = -1) :
    let r : Input F := ⟨n,H,D,P,L,t*L,t⟩
    let V := transported H (t*P) L n
    quad r = (2*H-t*P)*V ∧ cubic r = -t*V^2 := by
  rcases ht with rfl|rfl <;> simp only [quad,cubic,I,J,pencil,minor,transported] <;> constructor
  · linear_combination -(L^2+P^2)*he
  · linear_combination (norm := (unfold transported; ring1)) (P*transported H P L n)*he
  · linear_combination -(L^2+P^2)*he
  · linear_combination (norm := (unfold transported; ring1)) (P*transported H (-P) L n)*he

end
end Tidal.Tides
