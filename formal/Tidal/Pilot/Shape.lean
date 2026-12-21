import Tidal.Quadrature.Slice

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}

abbrev Plane := Fin 2 → ℝ
def pair (x r : ℝ) : Plane := ![x,r]

/-- The four entries of the mass-shell Hamiltonian and the term
from translating the covariant momentum by the orbit connection. -/
structure Form where
  l : Scalar
  m : Scalar
  k : Scalar
  speed : Scalar
  push : Scalar

namespace Form

def square (h : Form) (p : Point) (ρ : ℝ) :=
  h.l p^2+h.m p^2+h.k p^2+(h.speed p*ρ)^2
def ham (h : Form) (p : Point) (ρ : ℝ) := √(h.square p ρ)
def angle (h : Form) (p : Point) (ρ : ℝ) := h.speed p*(h.speed p*ρ/h.ham p ρ)
def slope (h : Form) (p : Point) (ρ : ℝ) :=
  (h.l p*ang h.l p+h.m p*ang h.m p+h.k p*ang h.k p+
    h.speed p*ρ*(ang h.speed p*ρ))/h.ham p ρ
def force (h : Form) (p : Point) (ρ : ℝ) := -h.slope p ρ-h.push p
def drive (h : Form) (t : ℝ) (p : Plane) :=
  pair (h.angle (t,p 0) (p 1)) (h.force (t,p 0) (p 1))

structure Valid (P : ℝ) (h : Form) : Prop where
  l : Smooth P h.l
  m : Smooth P h.m
  k : Smooth P h.k
  speed : Smooth P h.speed
  push : Smooth P h.push
  positive : ∀ p, 0 < h.l p
  causal : ∀ p, 0 < h.speed p

variable {h : Form}

theorem square_pos (hl : 0 < h.l p) (ρ : ℝ) : 0 < h.square p ρ := by
  unfold square; positivity

theorem ham_pos (hl : 0 < h.l p) (ρ : ℝ) : 0 < h.ham p ρ := sqrt_pos.mpr (square_pos hl ρ)

theorem sq (hl : 0 < h.l p) (ρ : ℝ) : h.ham p ρ^2 = h.square p ρ :=
  sq_sqrt (square_pos hl ρ).le

theorem components (hl : 0 < h.l p) (ρ : ℝ) :
    |h.l p| ≤ h.ham p ρ ∧ |h.m p| ≤ h.ham p ρ ∧ |h.k p| ≤ h.ham p ρ ∧
      |h.speed p*ρ| < h.ham p ρ := by
  have hh := ham_pos hl ρ
  rw [← sq_le_sq₀ (abs_nonneg _) hh.le,← sq_le_sq₀ (abs_nonneg _) hh.le,
    ← sq_le_sq₀ (abs_nonneg _) hh.le,← sq_lt_sq₀ (abs_nonneg _) hh.le]
  simp only [sq_abs,sq hl,square]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [sq_pos_of_pos hl,sq_nonneg (h.m p),sq_nonneg (h.k p),sq_nonneg (h.speed p*ρ)]

theorem travel (hl : 0 < h.l p) (hc : 0 < h.speed p) (ρ : ℝ) :
    |h.angle p ρ| < h.speed p := by
  rw [angle,abs_mul,abs_of_pos hc,abs_div,abs_of_pos (ham_pos hl ρ)]
  exact mul_lt_of_lt_one_right hc ((div_lt_one (ham_pos hl _)).mpr (components hl _).2.2.2)

theorem estimate (hl : 0 < h.l p) (ρ : ℝ) :
    |h.force p ρ| ≤ |ang h.l p| + |ang h.m p| + |ang h.k p| +
      |ang h.speed p| * |ρ| + |h.push p| := by
  obtain ⟨hl',hm,hk,hc⟩ := components hl ρ
  have hp := ham_pos hl ρ
  rw [force]
  apply (abs_sub ..).trans
  rw [abs_neg]
  apply add_le_add_left
  rw [slope,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (a := _ + _),mul_add,mul_add,mul_add]
  have he {a b : ℝ} (ha : |a| ≤ h.ham p ρ) : |a*b| ≤ h.ham p ρ*|b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  apply (abs_add_le ..).trans (add_le_add _ _)
  · apply (abs_add_le ..).trans (add_le_add _ (he hk))
    exact (abs_add_le ..).trans (add_le_add (he hl') (he hm))
  · rw [← abs_mul]; exact he hc.le

end Form

end
end Tidal.Pilot
