import Tidal.KasnerChart.Metric
import Tidal.Replica.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

open Replica (antiderivative antiderivative_diff antiderivative_smooth)
open Marked (Vector)

def straighten (s : Model) (α β : ℝ) (z : Vector) : Vector :=
  let x := z 2
  let m := z 1+antiderivative (s.b 1) x
  ![z 0+antiderivative (s.b 0) x+s.g.q (0,0)*m,
    m+2*(density s.g s.A-β)*(x/s.K),m+2*(density s.g s.A-α)*(x/s.K)]

def position (s : Model) (α β : ℝ) (z : Vector) :=
  s.K*(z 1-z 2)/(2*(α-β))

def recover (s : Model) (α β : ℝ) (z : Vector) : Vector :=
  let x := position s α β z
  let m := z 1-2*(density s.g s.A-β)*(x/s.K)
  ![z 0-s.g.q (0,0)*m-antiderivative (s.b 0) x,m-antiderivative (s.b 1) x,x]

theorem back (r : Roots s.g α β) (z : Vector) :
    position s α β (straighten s α β z) = z 2 := by
  have hk := s.positive
  have hd := sub_pos.mpr r.ordered
  simp only [position,straighten,Matrix.cons_val]
  field_simp
  ring

theorem left (r : Roots s.g α β) :
    Function.LeftInverse (recover s α β) (straighten s α β) := by
  intro z
  unfold recover
  rw [back r]
  funext i
  fin_cases i <;> simp [straighten]

theorem right (r : Roots s.g α β) :
    Function.RightInverse (recover s α β) (straighten s α β) := by
  intro z
  have he : 2*(α-β)*(position s α β z/s.K) = z 1-z 2 := by
    have hk := s.positive
    have hd := sub_pos.mpr r.ordered
    rw [position]
    field_simp
  funext i
  fin_cases i <;> simp [recover,straighten]
  linear_combination -he

theorem smooth (s : Model) (α β : ℝ) :
    ContDiff ℝ ∞ (straighten s α β) ∧ ContDiff ℝ ∞ (recover s α β) := by
  have h₀ := antiderivative_smooth (s.initial.smooth 0)
  have h₁ := antiderivative_smooth (s.initial.smooth 1)
  constructor <;> apply contDiff_pi.mpr <;> intro i <;> fin_cases i <;>
    simp [straighten,recover,position] <;> fun_prop

theorem periodic (s : Model) (i : Fin 2) (x : ℝ) :
    antiderivative (s.b i) (x+s.P) = antiderivative (s.b i) x+antiderivative (s.b i) s.P := by
  have he : ∀ x, HasDerivAt
      (fun z => antiderivative (s.b i) (z+s.P)-antiderivative (s.b i) z) 0 x := by
    intro y
    have hd := antiderivative_diff (s.initial.smooth i)
    apply (((hd (y+s.P)).comp y ((hasDerivAt_id' y).add_const s.P)).sub (hd y)).congr_deriv
    rw [s.initial.loop i y,mul_one,sub_self]
  have hh := conserved he x 0
  rw [zero_add,show antiderivative (s.b i) 0 = 0 by simp [antiderivative]] at hh
  linarith

theorem deck (s : Model) (α β : ℝ) (z : Vector) (a b : ℝ) :
    straighten s α β (z+![a,b,s.P]) =
      straighten s α β z+straighten s α β ![a,b,s.P] := by
  funext i
  fin_cases i <;> simp [straighten,periodic] <;> ring

end
end Tidal.KasnerChart
