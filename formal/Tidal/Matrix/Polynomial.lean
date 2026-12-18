import Tidal.Matrix.Affine

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! The pencil and its invariant polynomials preserve differentiation
and reduction modulo small errors by the same argument. -/

variable {ι F G : Type} [CommRing F] [CommRing G]

structure Rules (R : (ι → F) → G → Prop) : Prop where
  plus : ∀ {f g x y}, R f x → R g y → R (fun i => f i+g i) (x+y)
  minus : ∀ {f g x y}, R f x → R g y → R (fun i => f i-g i) (x-y)
  times : ∀ {f g x y}, R f x → R g y → R (fun i => f i*g i) (x*y)
  neg : ∀ {f x}, R f x → R (fun i => -f i) (-x)
  two : R (fun _ => 2) 2
  three : R (fun _ => 3) 3

structure Match (R : (ι → F) → G → Prop) (r : ι → Input F) (s : Input G) : Prop where
  n : R (fun i => (r i).n) s.n
  H : R (fun i => (r i).H) s.H
  D : R (fun i => (r i).D) s.D
  P : R (fun i => (r i).P) s.P
  J : R (fun i => (r i).J) s.J
  C : R (fun i => (r i).C) s.C
  t : R (fun i => (r i).t) s.t

theorem Rules.both {R : (ι → F) → G → Prop} {r : ι → Input F} {s : Input G}
    (h : Rules R) (e : Match R r s) :
    R (fun i => quad (r i)) (quad s) ∧ R (fun i => cubic (r i)) (cubic s) := by
  have E := h.plus (h.times e.J e.J) (h.times e.P e.P)
  have xx := h.plus (h.minus (h.times (h.times h.two e.H) e.P)
    (h.times (h.times h.two e.C) e.J)) (h.times (h.minus E (h.times h.three (h.times e.P e.P))) e.t)
  have xy := h.minus (h.plus (h.times (h.times h.two e.C) e.P)
    (h.times (h.times h.two (h.minus e.H e.n)) e.J))
    (h.times (h.times (h.times h.three e.J) e.P) e.t)
  have xb := h.times e.D e.J
  have yy := h.plus (h.minus (h.times (h.times h.two e.C) e.J)
    (h.times (h.times h.two (h.minus e.H e.n)) e.P))
    (h.times (h.minus E (h.times h.three (h.times e.J e.J))) e.t)
  have yb := h.times (h.neg e.D) e.P
  have bb := h.minus (h.times E e.t) (h.times (h.times h.two e.P) e.n)
  have mm := h.minus (h.times yy bb) (h.times yb yb)
  simp only [quad,cubic,I,J,minor,pencil,pow_two]
  exact ⟨h.plus (h.plus (h.minus (h.times xx xx) mm) (h.times xy xy)) (h.times xb xb),
    h.minus (h.minus (h.plus (h.times xx mm) (h.times (h.times (h.times h.two xy) xb) yb))
      (h.times (h.times xy xy) bb)) (h.times (h.times xb xb) yy)⟩

theorem complex_rules (s : Scale ι) : Rules (CRead s) :=
  ⟨CRead.add,CRead.sub,CRead.mul,CRead.neg,CRead.ofNat _ 2,CRead.ofNat _ 3⟩

abbrev D₁ (F : Type) [CommRing F] := QuadraticAlgebra F 0 0

structure First (s : Scale ι) (f : ι → D₁ ℂ) (z : D₁ (Z s.K)) : Prop where
  val : CRead s (fun i => (f i).re) z.re
  vel : CRead s (fun i => (f i).im) z.im

theorem first_rules (s : Scale ι) : Rules (First s) := by
  constructor
  · exact fun hf hg => ⟨hf.val.add hg.val,hf.vel.add hg.vel⟩
  · exact fun hf hg => ⟨hf.val.sub hg.val,hf.vel.sub hg.vel⟩
  · intro f g x y hf hg
    constructor
    · simp only [QuadraticAlgebra.re_mul,zero_mul,add_zero]
      exact hf.val.mul hg.val
    simp only [QuadraticAlgebra.im_mul,zero_mul,add_zero]
    exact (hf.val.mul hg.vel).add (hf.vel.mul hg.val)
  · exact fun hf => ⟨hf.val.neg,hf.vel.neg⟩
  · exact ⟨CRead.ofNat _ 2,CRead.zero _⟩
  · exact ⟨CRead.ofNat _ 3,CRead.zero _⟩

structure Tracks (t : ℝ) (f : ℝ → ℂ) (z : D₁ ℂ) : Prop where
  atPoint : f t = z.re
  velocity : HasDerivAt f z.im t

theorem track_rules (t : ℝ) : Rules (Tracks t) := by
  constructor
  · intro f g x y hf hg
    exact ⟨by simp [hf.atPoint,hg.atPoint], hf.velocity.add hg.velocity⟩
  · intro f g x y hf hg
    exact ⟨by simp [hf.atPoint,hg.atPoint], hf.velocity.sub hg.velocity⟩
  · intro f g x y hf hg
    refine ⟨by simp [hf.atPoint,hg.atPoint],?_⟩
    simpa [hf.atPoint,hg.atPoint,add_comm] using! hf.velocity.mul hg.velocity
  · exact fun hf => ⟨by simp [hf.atPoint],hf.velocity.neg⟩
  · exact ⟨rfl,hasDerivAt_const _ _⟩
  · exact ⟨rfl,hasDerivAt_const _ _⟩

end
end Tidal.Tides
