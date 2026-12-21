import Tidal.Quadrature.Read

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A B P t x κ θ c : ℝ} {F G Q : Scalar} {v : Sheet} {p : Collar.Piece}
  {o : Turn.Orbit} {f : ℝ → ℝ}
variable {R : Row} {j : Fin 6} {r : Point}
open Amplify
variable {g : World}
namespace Solution
variable (h : Solution P g)
include h

theorem waves (A x : ℝ) :
    (g.record A).U A 0 x = w g.v (A,x) ∧
    (g.record A).U A 1 x = u g.v (A,x) ∧
    (g.record A).U A 2 x = y g.v (A,x) ∧
    (g.record A).U A 3 x = z g.v (A,x) := by
  have hn := g.pos (A,x)
  have hx := h.df A x
  rw [← g.light] at hx
  simp only [Collar.Piece.U,World.record,hx,cut,exp_neg (g.f _),exp_neg (A+_)]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp

theorem rebuild (A : ℝ) : Moor.data A (g.record A) = row g.v A := by
  funext x
  obtain ⟨hw,hu,hy,hz⟩ := h.waves A x
  rw [Moor.data,hw,hu,hy,hz]
  have hl : -A-log ((g.record A).p .n x) = g.v (A,x) 0 := by
    change -A-log (exp (-A-g.v (A,x) 0)) = _
    rw [log_exp,sub_sub_cancel]
  have hb : 2*(g.record A).d x-log 2 = g.v (A,x) 1 := by
    change 2*((g.v (A,x) 1+log 2)/2)-log 2 = _
    ring
  rw [hl,hb]
  funext i
  fin_cases i <;> simp [row,pack,w,y,u,z] <;> ring

theorem through (A : ℝ) : Through P A (g.record A) g :=
  ⟨h,(h.rebuild A).symm,rfl,rfl⟩

end Solution

end
end Tidal.Quadrature
