import Tidal.Hodge.Trace
import Tidal.Geometry.Rest
import Tidal.Symmetry.Alternating

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Hodge
noncomputable section
open scoped NNReal

open Tidal.Frame Axis Tides
open scoped Matrix
variable {C D : Axis → Axis → Axis → Axis → ℝ} {M N : Mat}

open Geometry Weaver
variable (s : Model) (p : Point)

/-- Cᵢⱼₖₗ = g(eᵢ, R(eₖ,eₗ)eⱼ) in the marked orthonormal frame.
The lapse factors undo the scaling of the connection. -/
def weyl : Tensor :=
  fun i j k l => Frame.sign i*s.riemann p k l j i/(s.N p)^2

theorem alternating : Skew (weyl s p) := by
  have he (i j k l) : weyl s p i j k l = Symmetry.lower (s.jet p) k l j i/(s.N p)^2 := by
    rw [weyl,s.riemann_eq,Symmetry.lower]
  constructor
  · intro i j k l
    rw [he,he,Symmetry.last _ _ _ j i,neg_div]
  intro i j k l
  rw [he,he,Symmetry.first _ k l,neg_div]

theorem entries : Represents (weyl s p) (s.physical p) := by
  have h := s.equations p
  have he (i j) : s.physical p i j =
      Complex.ofReal ((s.N p^2)⁻¹) * (W (s.jet p).u (s.jet p).b).entry j i := by
    conv_lhs => rw [← s.symmetric p,Matrix.transpose_apply,s.physical_eq]
    rw [Complex.ofReal_inv,Complex.ofReal_pow,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
  have hs (i) : Frame.sign (space i) = 1 := by fin_cases i <;> rfl
  have hp (i) : Frame.sign (plus i) = 1 := by fin_cases i <;> rfl
  have ht (i j) : curvature (s.jet p) (space i) O O (space j) = _ := h.electric i j
  have hm (i j) : curvature (s.jet p) (plus i) (minus i) O (space j) =
      -(Frame.M (s.jet p).u (s.jet p).b).entry i j := neg_eq_iff_eq_neg.mp (h.magnetic i j)
  refine ⟨alternating s p,?_,?_,?_,?_⟩ <;> intro i j
  all_goals
    simp only [weyl,s.riemann_eq,hs,hp,one_mul,ht,hm,Boost.spatial h,Boost.mixed h,
      he,Boost.parts,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring

/-- Both quadratic invariants with the orientation ε₀₁₂₃ = 1. -/
theorem quadratic :
    product (weyl s p) (weyl s p) = 8*(s.scalar p).re ∧
    product (weyl s p) (dual (weyl s p)) = 8*(s.scalar p).im :=
  (entries s p).contractions (s.symmetric p)

end
end Tidal.Hodge
