import Tidal.Replica.Inference
import Tidal.Prism.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}
open Passage Shadow Panorama
variable {z : Train} {i : ℕ} {γ : ℝ → ℝ} {δ : ℝ}

def expansionMatrix (s : Model) (r : Reference) (t x : ℝ) : Expansion.Three :=
  (r.o.n t/r.o.h t) • Matrix.of (s.shape (r.site t x))

def curvature (s : Model) (r : Reference) (t x : ℝ) : Tides.Mat :=
  (↑(Prism.factor r.o t (r.angle x)/(r.units s)^2):ℂ) • s.physical (r.site t x)

namespace Copy
variable (h : Copy s r t x)
include h

theorem matrices :
    expansionMatrix s r t x = Prism.Scales r.o t (r.angle x) ∧
    s.pi (r.site t x) = Prism.Theta r.o t (r.angle x) ∧
    curvature s r t x = Prism.Weyl r.o t (r.angle x) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    change _ = (r.o.h t)⁻¹ * -Frame.gamma (r.polar t x).rates (space i) O (space j)
    rw [expansionMatrix,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,s.shape_eq,h.gamma]
    ring
  · ext i j
    rw [h.shape]
    change _ = (tr (r.polar t x).rates)⁻¹ * -Frame.gamma (r.polar t x).rates (space i) O (space j)
    ring
  have hu : (r.units s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (r.positive s).ne'
  rw [curvature,h.physical,smul_smul,Complex.ofReal_div,Complex.ofReal_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hu)]
  rfl

theorem prism {N k y ε : ℝ} {τ : ℂ} (hr : z.o = r.o)
    (hb : Prism.Twin (Prism.Scales z.o t (r.angle x)) (Prism.Theta z.o t (r.angle x))
      (Prism.Weyl z.o t (r.angle x)) N k y τ ε) :
    Prism.Twin (expansionMatrix s r t x) (s.pi (r.site t x)) (curvature s r t x) N k y τ ε := by
  rw [h.matrices.1,h.matrices.2.1,h.matrices.2.2,← hr]
  exact hb

theorem readings {ε η : ℝ} {σ : Zoom.Side} (hr : z.o = r.o)
    (hb : let M := Surge.observation z.o t (r.angle x)
      Prism.Readings (Tides.special M) (Optics.balance M) b ε η σ) :
    Prism.Readings (s.index (r.site t x)) (Optics.balance (s.physical (r.site t x))) b ε η σ := by
  rw [h.index,h.normal_ratio]
  rw [hr] at hb
  exact hb

end Copy

end
end Tidal.Replica
