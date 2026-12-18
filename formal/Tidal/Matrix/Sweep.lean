import Tidal.Matrix.Sample

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Sweep (H P q k a b : R) : Prop extends Shape q k a b where
  pos : 0 < H
  span : k = |P|/(2*H)

def point (H P h z : R) : Z R := ⟨P*h/(2*H),P*z/(2*H)⟩

namespace Sweep
variable {H P q k a b h z : R} (e : Sweep H P q k a b)
include e

theorem nz : P ≠ 0 := by
  intro hp
  have hh := e.radius
  rw [e.span,hp] at hh
  simp at hh

theorem equation : 4*H^2*a*b = P^2 := by
  rw [mul_assoc,Shape.product e.toShape,e.span,div_pow,sq_abs]
  have := e.pos
  field_simp
  ring

omit [IsStrictOrderedRing R] in
theorem radius_eq (hv : h^2+z^2 = 1) :
    ns (point H P h z) = k^2 := by
  rw [ns_eq,e.span,div_pow,sq_abs]
  simp only [point,div_pow,mul_pow,← add_div,← mul_add,hv,mul_one]

theorem direction (hz : z ≠ 0) : 0 < P*z*(point H P h z).im := by
  simp only [point,← mul_div_assoc,← sq]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero e.nz hz)) (by have := e.pos; positivity)

theorem equationC : 4*(cx H)^2*cx a*cx b = (cx P)^2 := by
  simpa only [map_mul,map_ofNat,map_pow] using congrArg cx e.equation

theorem axis (h z : R) :
    (cx P)^2*unit h z = (2*cx H*cx P)*point H P h z := by
  have := e.pos
  have re : point H P h z = cx (P/(2*H))*unit h z := by
    apply QuadraticAlgebra.ext <;> simp [point,unit] <;> field_simp
  have hp : P^2 = 2*H*P*(P/(2*H)) := by field_simp
  rw [re,← mul_assoc]
  exact congrArg (· * unit h z) (by
    simpa only [map_pow,map_mul,map_ofNat] using congrArg cx hp)

end Sweep

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H D P h z q k a b : s.K}

theorem Sample.tide (m : Sample s r n H D P h z) (e : Sweep H P q k a b)
    {v : ι → ℝ} (hv : ∀ᶠ i in s.u, |v i| ≤ 1) :
    let Z₀ := point H P h z
    let u := 2*cx H*cx P
    let V := u*(Z₀-cx b)
    let W := u*(Z₀-cx a)
    let L := u*(-ii s.K*cx (P*z)*Z₀)
    let d := rate (pair V W) (Pencil.prod V W) (dpair V W L L) (dprod V W L L)
    CRead s (fun i => quad (data (r i))) (pair V W) ∧
    CRead s (fun i => cubic (data (r i))) (Pencil.prod V W) ∧
    CRead s (fun i => S (r i)) (Pencil.S (mu a b Z₀)) ∧
    CRead s (fun i => velocity (r i) (v i)) d ∧
    pair V W ≠ 0 := by
  have he : 4*cx n*(cx H-cx n) = cx P^2+cx D^2 := by
    simpa only [map_mul,map_sub,map_pow,map_add,map_ofNat] using congrArg cx m.energy
  have hs : cx a+cx b = 1 := by rw [← map_add,e.sum,map_one]
  have hc := central_path he hs e.equationC (unit h z) (-ii s.K*cx (P*z)*unit h z)
  have hu : 2*cx H*cx P ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).mpr e.pos.ne')) ((map_ne_zero _).mpr e.nz)
  have hr := (e.circle (e.radius_eq m.unit_sq)).reduction _ hu
  have h1 (c : s.K) : cx P^2*unit h z-2*cx H*cx P*cx c = 2*cx H*cx P*(point H P h z-cx c) := by
    rw [e.axis,mul_sub]
  have h2 : cx P^2*(-ii s.K*cx (P*z)*unit h z) =
      2*cx H*cx P*(-ii s.K*cx (P*z)*point H P h z) := by rw [mul_left_comm,e.axis,mul_left_comm]
  dsimp only at hc hr ⊢
  rw [h1,h1,h2] at hc
  obtain ⟨hI,hJ,hS,hd⟩ := read_both (m.follows hv) hc.1 hc.2 hr.1
  exact ⟨hI,hJ,hr.2 ▸ hS,hd,hr.1⟩

end
end Tidal.Tides
