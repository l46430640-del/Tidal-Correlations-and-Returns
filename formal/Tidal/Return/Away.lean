import Tidal.Return.Scalar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Why the scalar estimate also controls the outer Kasner arcs. Replace
the near-wall amplitude A by the signed physical gradient J = A-C.
The quadratic coefficient and constant of the characteristic polynomial
are exactly the two transported scalars.
-/

namespace Tidal.Turn
noncomputable section
open Matrix

def outer (P J n F g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-P/2, J/2, 0; J/2, P/2-n, F/2; 0, F/2, n-g]

theorem characteristic {P A C n F g : ℝ → ℝ} {t : ℝ} (h : StateAt P A C n F g t) (x : ℝ) :
    det (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      outer (P t) (A t-C t) (n t) (F t) (g t)) =
      x^3 + g t * x^2 - invariant P A C n g t / 8 := by
  have he := congrArg (fun r => r*(x+P t/2)) h.constraint
  simp [det_fin_three, outer, invariant, energy]
  unfold energy at he
  linarith only [he]

def realIndex (a b c : ℝ) := 6*(a^3+b^3+c^3)^2/(a^2+b^2+c^2)^3

theorem kasner_index {a b c : ℝ} (h : a+b+c = 1) (hp : a*b+b*c+c*a = 0)
    (hn : a*b*c ≠ 0) : realIndex (-b*c) (-c*a) (-a*b) = -27*(a*b*c)/4 := by
  have h₂ : (-b*c)^2+(-c*a)^2+(-a*b)^2 = -2*(a*b*c) := by
    linarith only [congrArg (fun t => t^2) hp, congrArg (fun t => t*a*b*c) h]
  have h₃ : (-b*c)^3+(-c*a)^3+(-a*b)^3 = -3*(a*b*c)^2 := by
    have hh (u v w : ℝ) (he : u+v+w = 0) : u^3+v^3+w^3 = 3*u*v*w := by
      linear_combination (u^2+v^2+w^2-u*v-v*w-w*u)*he
    rw [hh _ _ _ (by linarith only [hp])]
    ring
  rw [realIndex, h₂, h₃]
  generalize a*b*c = u at hn ⊢
  field_simp
  ring

theorem gap {r : ℝ} (hr : 0 < r) (hr' : r < 1) (h : r ≠ 1/2) :
    let S := 27 * r^2 * (1-r)^2 / (4*(1-r+r^2)^3)
    0 < S ∧ 1 - S =
      (1+r)^2*(2-r)^2*(1-2*r)^2 / (4*(1-r+r^2)^3) ∧ S < 1 := by
  have hu : 0 < 1-r := by linarith
  have hv : 0 < 2-r := by linarith
  have hx : 0 < (1-2*r)^2 := sq_pos_of_ne_zero (by intro e; apply h; linarith)
  have he : 1 - 27 * r^2 * (1-r)^2 / (4*(1-r+r^2)^3) =
      (1+r)^2*(2-r)^2*(1-2*r)^2 / (4*(1-r+r^2)^3) := by
    field_simp
    ring
  refine ⟨by positivity, he, sub_pos.mp ?_⟩
  rw [he]
  positivity

end
end Tidal.Turn
