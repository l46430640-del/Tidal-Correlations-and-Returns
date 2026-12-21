import Tidal.Conservation.Interval
import Tidal.Conservation.Exchange

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Conservation
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Quadrature Evolve Geometry
open scoped ContDiff ENat Classical
variable {F G W : Scalar} {P A B t x c : ℝ}

variable (s : Model) (p : Point)

theorem extend (hf : ContDiff ℝ ∞ F) (hab : A < B)
    (he : ∀ r ∈ Ioo A B, F (r,x) = 0) (ht : t ∈ Icc A B) : F (t,x) = 0 := by
  have hc : IsClosed {r | F (r,x) = 0} :=
    isClosed_eq (hf.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  exact closure_minimal (show Ioo A B ⊆ {r | F (r,x) = 0} from fun r hr => he r hr) hc
    (by rw [closure_Ioo hab.ne];exact ht : t ∈ closure (Ioo A B))

theorem frozen (hab : A < B) (h : Conserved s A B) (ht : t ∈ Icc A B) (x : ℝ) :
    u s.g.v (t,x) = 0 ∧ y s.g.v (t,x) = 0 ∧ z s.g.v (t,x) = 0 ∧
      ang (w s.g.v) (t,x) = 0 := by
  have hr := s.solution.driven
  exact ⟨extend (sm_u hr).smooth hab (fun _ hi => (interior s h hi x).1) ht,
    extend (sm_y hr) hab (fun _ hi => (interior s h hi x).2) ht,
    extend (sm_z hr) hab (fun _ hi => no_shear s h hi x) ht,
    extend (F := ang (w s.g.v)) (diff_smooth (sm_w hr).smooth _)
      hab (fun _ hi => (motionless s h hi x).2) ht⟩

theorem homogeneous (hab : A < B) (h : Conserved s A B) (ht : t ∈ Icc A B)
    (x y' : ℝ) :
    s.g.f (t,x) = s.g.f (t,y') ∧ s.g.q (t,x) = s.g.q (t,y') ∧
    s.g.twist (t,x) = s.g.twist (t,y') ∧ w s.g.v (t,x) = w s.g.v (t,y') := by
  have hm := frozen s hab h ht
  refine ⟨spatially_constant s.solution.first.smooth ?_ x y',
    spatially_constant s.solution.second.smooth ?_ x y',spatially_constant s.solution.sm_d ?_ x y',
    spatially_constant (sm_w s.solution.driven).smooth (fun r => (hm r).2.2.2) x y'⟩
  · intro r
    rw [s.solution.tilt,(hm r).2.1,zero_div]
  · intro r
    rw [s.solution.shear,(hm r).2.2.1,mul_zero,zero_div]
  intro r
  have hex := orthogonal s (t,r)
  rw [s.solution.tilt,(hm r).2.1,zero_div,mul_zero,velocity,current,(hm r).2.2.1,mul_zero,
    zero_mul,zero_div,add_zero,neg_zero] at hex
  exact (mul_eq_zero.mp hex).resolve_left two_ne_zero

theorem drop (hab : A < B) (ht : t ∈ Icc A B) {x y : ℝ}
    (hq : s.g.q (t,x) ≠ s.g.q (t,y)) :
    total s s.energy B < total s s.energy A :=
  ((decay s) hab.le).lt_of_ne fun h' =>
    hq (homogeneous s hab h'.symm ht x y).2.1

end
end Tidal.Conservation
