import Tidal.Conservation.Rigidity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem equality_iff (hab : A < B) :
    Conserved s A B ↔ ∀ t ∈ Icc A B, ∀ x,
      u s.g.v (t,x) = 0 ∧ y s.g.v (t,x) = 0 ∧ z s.g.v (t,x) = 0 := by
  constructor
  · intro h t ht x
    obtain ⟨hu,hy,hz,_⟩ := frozen s hab h ht x
    exact ⟨hu,hy,hz⟩
  intro h
  have hv (t : ℝ) (ht : t ∈ uIcc A B) : HasDerivAt (total s s.energy) 0 t := by
    refine (derivative s t).congr_deriv ?_
    rw [uIcc_of_le hab.le] at ht
    have hh : (fun x => loss s (t,x)) = fun _ => 0 := by
      funext x
      rw [loss,(h t ht x).1,(h t ht x).2.1]
      ring
    simp only [total,hh,intervalIntegral.integral_zero,neg_zero]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0)
    hv intervalIntegrable_const
  exact sub_eq_zero.mp (by rw [← he,intervalIntegral.integral_zero]) |>.symm

end
end Tidal.Conservation
