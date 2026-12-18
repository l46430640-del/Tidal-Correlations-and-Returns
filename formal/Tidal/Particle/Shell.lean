import Tidal.Particle.Flow

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Tangent vector in the orthonormal frame. All velocities are
past-directed; the three spatial momenta have no size restriction. -/

open Axis Sky

structure Velocity where
  G : ℝ
  x : ℝ
  y : ℝ
  b : ℝ

def Velocity.unit (u : Velocity) := 0 < u.G ∧ u.G^2 = 1+u.x^2+u.y^2+u.b^2
def Velocity.atAxis (u : Velocity) : Axis → ℝ
  | O => u.G
  | X => u.x
  | Y => u.y
  | B => u.b

def mark (o : Orbit) (c m k : ℝ) : Mark := ⟨c-2*o.h o.a,m,k⟩

def frameAt (o : Orbit) (a : Mark) (t x ρ : ℝ) : Velocity :=
  ⟨(back o t).W a x ρ/base o t x, a.m/U o t x,
    (back o t).L a x/V o t x, ρ/base o t x⟩

def velocity (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :=
  frameAt o a t (p t 0) (p t 1)

theorem shear_eq (o : Orbit) (c m k t x : ℝ) :
    (back o t).Q (mark o c m k) x = shear o c t x := by
  simp only [Sky.Q,mark,back,shear]
  ring

variable {o : Orbit} {t : ℝ} {a : Mark} {p : ℝ → Plane}

theorem mass_decomposition (hr : 0 < o.R t) (hp : 0 < o.φ t) (a : Mark) (x : ℝ) :
    (back o t).mass a x = base o t x^2*
      (1+(a.m/U o t x)^2+((back o t).L a x/V o t x)^2) := by
  have hu := root_pos (o.s t) x
  simp only [mass,F,back,base,U,V,mul_pow,sq_sqrt hp.le]
  rw [← root_sq]
  field_simp

theorem unit_of (hr : 0 < o.R t) (hp : 0 < o.φ t) (a : Mark) (x ρ : ℝ) :
    (frameAt o a t x ρ).unit := by
  have hb : 0 < base o t x := mul_pos (mul_pos hr (sqrt_pos.mpr hp)) (root_pos ..)
  have hs : (back o t).good := ⟨hr,hp⟩
  refine ⟨div_pos (W_pos a x ρ hs) hb,?_⟩
  simp only [frameAt,div_pow,W_sq a x ρ hs,mass_decomposition hr hp]
  field_simp
  ring

theorem unit (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) : (frameAt o a t x ρ).unit :=
  unit_of (o.rpos ht) (o.φpos ht) a x ρ

theorem Velocity.spatial {u : Velocity} (h : u.unit) :
    1 ≤ u.G ∧ |u.x| < u.G ∧ |u.y| < u.G ∧ |u.b| < u.G := by
  have hp := h.1
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [h.2,sq_nonneg u.x,sq_nonneg u.y,sq_nonneg u.b]
  all_goals
    rw [← sq_lt_sq₀ (abs_nonneg _) hp.le,sq_abs]
    linarith [h.2,sq_nonneg u.x,sq_nonneg u.y,sq_nonneg u.b]

theorem angular_eq (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    ρ/(back o t).W a x ρ = (frameAt o a t x ρ).b/(frameAt o a t x ρ).G := by
  have hb := base_pos ht x
  simp only [frameAt]
  field_simp

theorem Flight.tangent (h : Flight o a p) (ht : 0 ≤ t) :
    HasDerivAt (fun s => p s 0) (o.R t*((velocity o a p t).b/(velocity o a p t).G)) t := by
  rw [velocity,← angular_eq (h.zero.le.trans ht)]
  exact h.angular ht

theorem twisted (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    (back o t).L a x*o.φ t/base o t x =
      2*(pose o t x).rates.p*(frameAt o a t x ρ).y := by
  have he := connection_speed ht x
  have hv := V_pos ht x
  have hb := base_pos ht x
  simp only [frameAt]
  field_simp
  linear_combination (back o t).L a x*he

theorem pressure (ht : o.a ≤ t) (a : Mark) (x ρ : ℝ) :
    let u := (pose o t x).rates
    let v := frameAt o a t x ρ
    o.R t*v.G*(back o t).force a x ρ/base o t x =
      -u.a*(1+2*v.x^2)+2*u.z*v.x*v.y := by
  have hr := o.rpos ht
  have hh := o.φpos ht
  have hb := base_pos ht x
  have hw := W_pos a x ρ (back_good ht)
  have hu := root_pos (o.s t) x
  have hs : 0 < √(o.φ t) := sqrt_pos.mpr hh
  simp only [frameAt,Sky.force]
  rw [show o.R t*((back o t).W a x ρ/base o t x)*
    (-(back o t).slope a x/(back o t).W a x ρ)/base o t x =
    -(o.R t*(back o t).slope a x)/base o t x^2 by field_simp]
  simp only [Sky.slope,F,J,pose,Polar.rates,Orbit.j,spin,U,V,back,base,mul_pow,sq_sqrt hh.le]
  rw [← root_sq]
  field_simp
  ring_nf

end
end Tidal.Particle
