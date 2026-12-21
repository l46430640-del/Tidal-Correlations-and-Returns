import Tidal.FreeFall.Side

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis

theorem energy (hu : ∀ a, (u a).unit)
    (hx : HasDerivAt (fun s => (u s).x) (acceleration r (u t) X/(u t).G) t)
    (hy : HasDerivAt (fun s => (u s).y) (acceleration r (u t) Y/(u t).G) t)
    (hb : HasDerivAt (fun s => (u s).b) (acceleration r (u t) B/(u t).G) t) :
    HasDerivAt (fun s => (u s).G) (acceleration r (u t) O/(u t).G) t := by
  obtain ⟨hg,he⟩ := hu t
  have hd : HasDerivAt (fun s => 1+(u s).x^2+(u s).y^2+(u s).b^2)
      (2*acceleration r (u t) O) t := by
    apply ((((hx.pow 2).const_add 1).add (hy.pow 2)).add (hb.pow 2)).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    linarith only [Particle.accel_orthogonal r (u t)]
  have hh := hd.sqrt (he ▸ (sq_pos_of_pos hg).ne')
  rw [← he,sqrt_sq hg.le,mul_div_mul_left _ _ (two_ne_zero' ℝ)] at hh
  exact hh.congr_of_eventuallyEq (.of_forall fun s => by dsimp only; rw [← (hu s).2,sqrt_sq (hu s).1.le])

def Parallel (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  (u t).unit ∧
  HasDerivAt α (AreaWave.a s.g.v (t,α t)*((u t).b/(u t).G)) t ∧
  ∀ i, HasDerivAt (fun w => (u w).atAxis i)
    (acceleration (s.rates (t,α t)) (u t) i/(u t).G) t

def line (γ : ℝ → Plane) (t : ℝ) := γ t 0

theorem boost (s : Model) (μ : Plane) (γ : ℝ → Plane) (t : ℝ) :
    (velocity (form s μ) γ t).unit := unit ((valid s μ).positive _) _

theorem parallel (hf : Flight (form s μ) γ t) :
    Parallel s (line γ) (velocity (form s μ) γ) t := by
  refine ⟨boost ..,?_,?_⟩
  · apply hf.dposition.congr_deriv
    exact angle ((valid s μ).positive _) _
  intro i
  cases i with
  | O => exact energy (boost s μ γ) (dx hf) (dy hf) (db hf)
  | X => exact dx hf
  | Y => exact dy hf
  | B => exact db hf

end
end Tidal.FreeFall
