import Tidal.Evolve.Angular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Evolve
noncomputable section
open scoped NNReal

open Weighted Real AreaWave Weaver Amplify
open scoped ContDiff ENat
variable {f g : Scalar} {u v : Sheet} {ρ : ℝ → ℝ}
  {P w s x t C U Z J K κ E : ℝ} {k j m : ℕ} {o : Turn.Orbit}

def row (u : Sheet) (s : ℝ) : Row := fun x => u (s,x)
def coord (u : Sheet) (i : Fin 6) (p : Point) := u p i
def error (u v : Sheet) (i : Fin 6) : Scalar := coord u i-coord v i

structure Driven (u : Sheet) (ρ : ℝ → ℝ) (P : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  period : ∀ s, Function.Periodic (row u s) P
  law : ∀ s x i, HasDerivAt (fun t => u (t,x) i) (ρ s*rhs (row u s) i x) s

namespace Driven
variable (hu : Driven u ρ P)
include hu

theorem field (i) : ContDiff ℝ ∞ (coord u i) := contDiff_pi.mp hu.smooth i

theorem spatial (s i) : ContDiff ℝ ∞ (col (row u s) i) :=
  cut_smooth (hu.field i) s

theorem err (hv : Driven v ρ P) (i) : ContDiff ℝ ∞ (error u v i) :=
  (hu.field i).sub (hv.field i)

theorem fixed (hv : Driven v ρ P) (s x y : ℝ) (i : Fin 6) :
    rad (error u v i) (s,y)+ρ s*vel (row u s) i x*ang (error u v i) (s,y) =
      ρ s*residual (row u s) (row v s) i x y := by
  have hh := (hu.err hv i).differentiable (by simp) (s,y)
  have ht := (radial hh).unique ((hu.law s y i).sub (hv.law s y i))
  have hx : deriv (col (row u s) i-col (row v s) i) y = ang (error u v i) (s,y) :=
    (angular hh).deriv
  rw [ht,Amplify.residual,hx]
  ring

theorem jet_curve (hv : Driven v ρ P) (s x w : ℝ) (i : Fin 6) (j : ℕ) :
    ∃ c : ℝ → ℝ, c s = x ∧ HasDerivAt (fun t => jet w j (cut (error u v i) t) (c t))
      (ρ s * jet w j (residual (row u s) (row v s) i x) x) s := by
  obtain ⟨c,hc,hd⟩ := tangent (hu.err hv i) s x (ρ s) (vel (row u s) i x) w j
  refine ⟨c,hc,hd.congr_deriv ?_⟩
  simp only [hu.fixed hv,jet,iteratedDeriv_const_mul_field,mul_left_comm]

end Driven

end
end Tidal.Evolve
