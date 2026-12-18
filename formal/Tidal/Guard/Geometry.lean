import Tidal.Guard.Digit

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z : Z R} {l : R}

structure Fits (x y z : Z R) : Prop where
  zero : x = -(y+z)
  distinct : x ≠ y
  band : ∃ m, 0 < m ∧ m ≤ ns x ∧ m ≤ ns y ∧ m ≤ ns z ∧
    ns (x^2+y^2+z^2) < 36*m*m

theorem cubic_ns (hx : x = -(y+z)) :
    ns (x*x*x+y*y*y+z*z*z) = 9*ns x*ns y*ns z := by
  have hh : x*x*x+y*y*y+z*z*z = 3*x*y*z := by rw [hx]; ring
  have hn : ns (3:Z R) = 9 := by
    rw [show (3:Z R) = 1+1+1 by ring,ns_eq]
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
    ring
  rw [hh,map_mul,map_mul,map_mul,hn]

private theorem ns_two : ns (2:Z R) = 4 := by
  rw [← one_add_one_eq_two,ns_eq]
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  ring

-- Apply weighted Cauchy to x^2 = (x^2+y^2+z^2)/2 + y*z.
private theorem cauchy (a b : Z R) :
    3*ns (a+b) ≤ 4*ns a + 12*ns b := by
  simp only [ns_eq,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  linarith only [sq_nonneg (a.re-3*b.re),sq_nonneg (a.im-3*b.im)]

private theorem one_mode (hx : x = -(y+z)) {m : R} (hm : 0 < m)
    (h₁ : m ≤ ns x) (h₂ : m ≤ ns y) (h₃ : m ≤ ns z)
    (ht : ns (x^2+y^2+z^2) < 36*m*m) :
    ns x * ns (x*x+y*y+z*z) < 4*ns (x*x*x+y*y*y+z*z*z) ∧
    ns x ^ 3 < 2*ns (x*x*x+y*y*y+z*z*z) := by
  have hp := hm.trans_le h₁
  have hu := hm.trans_le h₂
  have he : ns (x^2+y^2+z^2) < 36*ns y*ns z := ht.trans_le (by gcongr)
  have hb := cauchy (x^2+y^2+z^2) (2*(y*z))
  rw [show x^2+y^2+z^2+2*(y*z) = 2*x^2 by rw [hx]; ring,map_mul,map_pow,
    map_mul,map_mul,ns_two] at hb
  have hl : ns x ^ 2 < 18*ns y*ns z := by linarith only [he,hb,ns_nonneg (x^2+y^2+z^2)]
  rw [cubic_ns hx,← sq x,← sq y,← sq z]
  constructor <;> linarith only [mul_lt_mul_of_pos_left he hp,mul_lt_mul_of_pos_left hl hp]

private theorem Fits.control (h : Fits x y z) {p r : R} (hp : 0 < p)
    (hr : r ≤ p * max (max (ns x) (ns y)) (ns z)) :
    r * ns (x*x+y*y+z*z) < 4*p*ns (x*x*x+y*y*y+z*z*z) ∧
    r^3 < 2*p^3*ns (x*x*x+y*y*y+z*z*z) := by
  obtain ⟨m,hm,hx,hy,hz,ht⟩ := h.band
  have hh : ∀ w, w = ns x ∨ w = ns y ∨ w = ns z →
      w * ns (x*x+y*y+z*z) < 4*ns (x*x*x+y*y*y+z*z*z) ∧
      w ^ 3 < 2*ns (x*x*x+y*y*y+z*z*z) := by
    rintro _ (rfl | rfl | rfl)
    · exact one_mode h.zero hm hx hy hz ht
    · rw [add_comm (x*x),add_comm (x*x*x)]
      exact one_mode (by rw [h.zero]; ring) hm hy hx hz (by rwa [add_comm (y^2)])
    rw [add_right_comm,add_comm (x*x),add_right_comm (x*x*x),add_comm (x*x*x)]
    exact one_mode (by rw [h.zero]; ring) hm hz hx hy (by rwa [add_comm (z^2),add_right_comm])
  have he := hh _ (show max (max (ns x) (ns y)) (ns z) = ns x ∨
      max (max (ns x) (ns y)) (ns z) = ns y ∨ max (max (ns x) (ns y)) (ns z) = ns z by
    rcases max_choice (max (ns x) (ns y)) (ns z) with h'|h'
    · rw [h']
      exact (max_choice (ns x) (ns y)).imp_right Or.inl
    exact .inr (.inr h'))
  constructor
  · exact (mul_le_mul_of_nonneg_right hr (ns_nonneg _)).trans_lt
      (by linarith only [mul_lt_mul_of_pos_left he.1 hp])
  have hh' := (Odd.strictMono_pow (by decide : Odd 3)).monotone hr
  rw [mul_pow] at hh'
  exact hh'.trans_lt (by linarith only [mul_lt_mul_of_pos_left he.2 (pow_pos hp 3)])

/-- Squaring before or after a boost gives the same amplification. The
ratio of the two limiting powers is the squared axial modulus. -/
theorem Fits.sharp (h : Fits x y z) :
    4*ns (x*x-y*y) * ns (x*x+y*y+z*z) <
      4*(4*ns (x-y))*ns (x*x*x+y*y*y+z*z*z) ∧
    (4*ns (x*x-y*y))^3 < 2*(4*ns (x-y))^3*ns (x*x*x+y*y*y+z*z*z) := by
  have hp := ns_pos.mpr (sub_ne_zero.mpr h.distinct)
  apply h.control (by positivity)
  rw [show x*x-y*y = (x-y)*(-z) by rw [h.zero]; ring,map_mul,
    show ns (-z) = ns z by simp [ns_eq],← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

theorem Fits.rest (h : Fits x y z) :
    (ns x^2+ns y^2+ns z^2)*ns (x*x+y*y+z*z) <
      4*(ns x+ns y+ns z)*ns (x*x*x+y*y*y+z*z*z) ∧
    (ns x^2+ns y^2+ns z^2)^3 < 2*(ns x+ns y+ns z)^3*ns (x*x*x+y*y*y+z*z*z) := by
  obtain ⟨m,hm,hx,hy,hz,_⟩ := h.band
  have hp := hm.trans_le hx
  have hq := hm.trans_le hy
  have hr := hm.trans_le hz
  apply h.control (by positivity)
  rw [add_mul,add_mul, sq,sq,sq]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_left ..)) hp.le)
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_left ..)) hq.le))
    (mul_le_mul_of_nonneg_left (le_max_right ..) hr.le)

theorem fit_pair (hh : Simple x y z) (hx : x = -(y+z)) (hl : 0 < l)
    (h₁ : l ≤ ns x) (h₂ : l ≤ ns y) (h₃ : l ≤ ns z)
    (ht : ns (Pencil.pair y z) < (3*l)^2) :
    Fits x y z ∧ Fits x z y := by
  have he : x^2+y^2+z^2 = 2*Pencil.pair y z := by rw [hx,Pencil.pair]; ring
  have hp : ns (x^2+y^2+z^2) < 36*l*l := by rw [he,map_mul,ns_two]; linarith
  refine ⟨⟨hx,hh.xy,l,hl,h₁,h₂,h₃,hp⟩,
    ⟨by rwa [add_comm],hh.xz,l,hl,h₁,h₃,h₂,?_⟩⟩
  rwa [add_right_comm]

end
end Tidal.Guard
