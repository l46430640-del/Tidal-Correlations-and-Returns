import Tidal.Insertion.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
abbrev Param := Turn.State × ℝ

structure Varies (D : Turn.State → Collar.Piece) : Prop where
  field : ∀ j, ContDiff ℝ ∞ (fun z : Param => (D z.1).p j z.2)
  twist : ContDiff ℝ ∞ (fun z : Param => (D z.1).d z.2)
  shear : ContDiff ℝ ∞ (fun z : Param => (D z.1).q z.2)
  pos : ∀ w x, 0 < (D w).p .n x

variable {D : Turn.State → Collar.Piece}

theorem differentiating {f : Param → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Param => deriv (fun y => f (z.1,y)) z.2) := by
  simpa using! Regularity.family hf 1

theorem Varies.slice (h : Varies D) (E : ℝ) :
    ContDiff ℝ ∞ (fun z : Param => Reduced.slice E (D z.1) z.2) := by
  have hf := differentiating (h.field .f)
  have h₀ := (h.field .n).log (fun z => (h.pos z.1 z.2).ne')
  have hi := (h.field .n).inv (fun z => (h.pos z.1 z.2).ne')
  have hd := h.twist
  have hw := h.field .w
  have hq := h.field .F
  have hm := h.field .M
  have h₁ := h.field .f
  apply contDiff_pi.mpr
  rintro (i|(_|_))
  · have h₂ := (contDiff_const (c := exp (-E))).mul (hi.mul hf)
    have hu := ((((contDiff_const (c := E)).add h₁).neg.exp).mul hi).mul hm
    have hz := (h₁.exp.mul hi).mul hq
    fin_cases i
    · exact contDiff_const.sub h₀
    · exact (contDiff_const.mul hd).sub contDiff_const
    · exact hw.add h₂
    · exact hw.sub h₂
    · exact hu.add hz
    exact hu.sub hz
  · exact h₁
  exact h.shear

end
end Tidal.Insertion
