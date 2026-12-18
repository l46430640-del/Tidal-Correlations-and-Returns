import Tidal.Particle.Along

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Converse reduction by Killing momenta: these trajectories exhaust
all timelike directions and all solutions of the geodesic equation. -/

open Axis Sky

structure Geodesic (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) : Prop where
  zero : o.a = 0
  unit : ∀ t, 0 ≤ t → (u t).unit
  angle : ∀ t, 0 ≤ t → HasDerivAt θ (o.R t*((u t).b/(u t).G)) t
  law : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => (u s).atAxis i)
    (acceleration (pose o t (θ t)).rates (u t) i/(u t).G) t

variable {o : Orbit} {a : Mark} {p : ℝ → Plane} {u : ℝ → Velocity} {θ : ℝ → ℝ} {t : ℝ}

theorem Flight.projects (h : Flight o a p) :
    Geodesic o (fun s => p s 0) (velocity o a p) :=
  ⟨h.zero,fun _ ht => h.boost ht,fun _ ht => h.tangent ht,fun _ ht => h.geodesic ht⟩

def first (o : Orbit) (t x : ℝ) (v : Velocity) := U o t x*v.x
def second (o : Orbit) (c t x : ℝ) (v : Velocity) :=
  V o t x*v.y+shear o c t x*first o t x v
def transverse (o : Orbit) (t x : ℝ) (v : Velocity) := base o t x*v.b

def given (o : Orbit) (c x : ℝ) (v : Velocity) :=
  mark o c (first o 0 x v) (second o c 0 x v)

theorem velocity_ext {v w : Velocity} (hv : v.unit) (hw : w.unit)
    (hx : v.x = w.x) (hy : v.y = w.y) (hb : v.b = w.b) : v = w := by
  have hg := hv.2
  rw [hx,hy,hb,← hw.2] at hg
  have he : v.G = w.G := by nlinarith [hv.1,hw.1]
  cases v; cases w; congr

theorem inverse (ht : o.a ≤ t) (c x : ℝ) (v : Velocity) (hv : v.unit) :
    frameAt o (mark o c (first o t x v) (second o c t x v)) t x (transverse o t x v) = v := by
  have hu := U_pos o t x
  have hw := V_pos ht x
  have hb := base_pos ht x
  apply velocity_ext (unit ht ..) hv
  · exact mul_div_cancel_left₀ _ hu.ne'
  · simp only [frameAt,Sky.L,shear_eq]
    simp [mark,second,hw.ne']
  · exact mul_div_cancel_left₀ _ hb.ne'

theorem constant {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : ∀ s, 0 ≤ s → HasDerivAt f 0 s) : f t = f 0 :=
  le_antisymm (decreases ht fun s hs => ⟨_,hf s hs.1,le_rfl⟩)
    (neg_le_neg_iff.mp (decreases (f := fun u => -f u) ht fun s hs => ⟨_,(hf s hs.1).neg,by simp⟩))

namespace Geodesic
variable (h : Geodesic o θ u)
include h

theorem kill₁ (ht : 0 ≤ t) :
    HasDerivAt (fun s => first o s (θ s) (u s)) 0 t := by
  have hd := d_U (h.zero.le.trans ht) (h.angle _ ht)
  have hp := (h.unit _ ht).1
  convert! hd.mul (h.law t ht X) using 1
  rw [accel_x]
  simp only [Velocity.atAxis]
  field_simp
  ring

theorem kill₂ (ht : 0 ≤ t) (c : ℝ) :
    HasDerivAt (fun s => second o c s (θ s) (u s)) 0 t := by
  have hu := h.zero.le.trans ht
  have hd := d_V hu (h.angle _ ht)
  have he := d_Q hu (h.angle _ ht) (mark o c 0 0)
  simp only [shear_eq] at he
  have hp := (h.unit _ ht).1
  have hx := U_pos o t (θ t)
  convert! (hd.mul (h.law t ht Y)).add (he.mul (h.kill₁ ht)) using 1
  rw [accel_y]
  simp only [Velocity.atAxis,first]
  field_simp
  ring

theorem representation (c : ℝ) (ht : 0 ≤ t) :
    u t = frameAt o (given o c (θ 0) (u 0)) t (θ t) (transverse o t (θ t) (u t)) := by
  have he := inverse (h.zero.le.trans ht) c (θ t) (u t) (h.unit _ ht)
  rw [constant (f := fun s => first o s (θ s) (u s)) ht (fun _ hs => h.kill₁ hs),
    constant (f := fun s => second o c s (θ s) (u s)) ht (fun _ hs => h.kill₂ hs c)] at he
  exact he.symm

end Geodesic

def reduce (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) (s : ℝ) : Plane :=
  ![θ s,transverse o s (θ s) (u s)]

theorem reduction (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    let r := (pose o t x).rates
    let v := frameAt o a t x ρ
    (r.n-tr r+r.a*(v.b/v.G))*base o t x*v.b+base o t x*(acceleration r v B/v.G) =
      (back o t).drive a ![x,ρ] 1 := by
  let u := frameAt o a t x ρ
  let r := (pose o t x).rates
  have hg : r.g = -r.a := by simp [r,Polar.rates]; ring
  have h : u.unit := unit ht _ _ _
  have hu : 0 < u.G := h.1
  have hb := base_pos ht x
  have hd : o.R t*u.G*(back o t).force a x ρ/base o t x =
      -r.a*(1+2*u.x^2)+2*r.z*u.x*u.y := pressure ht a x ρ
  have hk : (back o t).L a x*o.φ t/base o t x = 2*r.p*u.y := twisted ht a x ρ
  change (r.n-tr r+r.a*(u.b/u.G))*base o t x*u.b+base o t x*(acceleration r u B/u.G) =
    o.R t*(back o t).force a x ρ-(back o t).L a x*o.φ t
  rw [accel_b,hg]
  field_simp at hd hk ⊢
  linear_combination -hd + u.G*hk - r.a*base o t x*h.2

namespace Geodesic
variable (h : Geodesic o θ u)
include h

theorem flight (c : ℝ) : Flight o (given o c (θ 0) (u 0)) (reduce o θ u) := by
  let a := given o c (θ 0) (u 0)
  refine ⟨h.zero,fun t ht => hasDerivAt_pi.mpr ?_⟩
  have hs := h.zero.le.trans ht
  have he := h.representation c ht
  let ρ := transverse o t (θ t) (u t)
  intro i
  fin_cases i
  · have hv := h.angle t ht
    rw [he,← angular_eq hs] at hv
    exact hv
  · have hd := (d_base hs (h.angle t ht)).mul (h.law t ht B)
    have hb := reduction hs a (θ t) ρ
    change u t = frameAt o a t (θ t) ρ at he
    dsimp only at hb
    rw [← he] at hb
    simp only [Velocity.atAxis, hb] at hd
    exact hd

theorem unique (c : ℝ) {v : ℝ → Velocity} {ϑ : ℝ → ℝ} (g : Geodesic o ϑ v)
    (hx : θ 0 = ϑ 0) (hu : u 0 = v 0) (ht : 0 ≤ t) :
    θ t = ϑ t ∧ u t = v t := by
  have he : reduce o θ u t = reduce o ϑ v t := by
    have h0 : reduce o θ u 0 = reduce o ϑ v 0 := by simp only [reduce,hx,hu]
    rw [(h.flight c).eq ht,(g.flight c).eq ht,h0,hx,hu]
  have hi : θ t = ϑ t := congrFun he 0
  have hk : transverse o t (θ t) (u t) = transverse o t (ϑ t) (v t) := congrFun he 1
  refine ⟨hi,?_⟩
  conv_lhs => rw [h.representation c ht,hk,hx,hu,hi]
  exact (g.representation c ht).symm

end Geodesic

def launch (o : Orbit) (c x : ℝ) (v : Velocity) :=
  path o (given o c x v) ![x,transverse o 0 x v]

theorem all_directions (h0 : o.a = 0) (c x : ℝ) (v : Velocity) (hv : v.unit) :
    let p := launch o c x v
    let u := velocity o (given o c x v) p
    Geodesic o (fun t => p t 0) u ∧ p 0 0 = x ∧ u 0 = v := by
  refine ⟨(flies h0 ..).projects,?_,?_⟩
  · simp [launch]
  · simp only [velocity,launch,path_zero]
    exact inverse h0.le c x v hv

end
end Tidal.Particle
