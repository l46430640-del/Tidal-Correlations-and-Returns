import Tidal.Conservation.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (h : Primitive F G W)
include h

theorem integral (hf : ContDiff ℝ ∞ F) (t x y : ℝ) :
    (∫ z in x..y, F (t,z)) = W (t,y)-W (t,x) := by
  have hc : Continuous (fun z => F (t,z)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => h.angular t z) (hc.intervalIntegrable ..)

theorem across (hg : Smooth P G) (t x : ℝ) :
    W (t,x+P)-W (t,x) = W (0,x+P)-W (0,x) := by
  refine fixed (g := fun y => W (y,x+P)) (f := fun y => W (y,x)) (fun y => ?_) 0 t
  exact ⟨_,(h.temporal _ _).congr_deriv (hg.loop y x),h.temporal _ _⟩

theorem around (hf : Smooth P F) (t x : ℝ) :
    W (t,x+P)-W (t,x) = W (t,P)-W (t,0) := by
  have e := fixed (g := fun y => W (t,y+P)) (f := fun y => W (t,y))
    (fun y => show ∃ d, HasDerivAt (fun z => W (t,z+P)) d y ∧
        HasDerivAt (fun z => W (t,z)) d y from by
      have hd := (h.angular t (y+P)).comp_of_eq y ((hasDerivAt_id' y).add_const P) rfl
      refine ⟨F (t,y),hd.congr_deriv ?_,h.angular _ _⟩
      rw [mul_one]
      exact hf.loop t y) 0 x
  simpa only [zero_add] using e

theorem monodromy (hf : Smooth P F) (hg : Smooth P G) (t x : ℝ) :
    W (t,x+P)-W (t,x) = ∫ y in (0:ℝ)..P, F (0,y) := by
  rw [across h hg,around h hf,integral h hf.smooth]

theorem circulation (hf : ContDiff ℝ ∞ F) (hg : Smooth P G) (t : ℝ) :
    (∫ y in (0:ℝ)..P, F (t,y)) = ∫ y in (0:ℝ)..P, F (0,y) := by
  rw [integral h hf,integral h hf]
  simpa only [zero_add] using across h hg t 0

theorem periodic_iff (hf : Smooth P F) (hg : Smooth P G) :
    Smooth P W ↔ (∫ y in (0:ℝ)..P, F (0,y)) = 0 := by
  refine ⟨fun hh => ?_,fun he => ⟨h.smooth,fun t x => sub_eq_zero.mp ?_⟩⟩
  · rw [integral h hf.smooth]
    exact sub_eq_zero.mpr (by simpa only [cut,zero_add] using hh.loop 0 0)
  exact (monodromy h hf hg t x).trans he

end
end Tidal.Conservation
