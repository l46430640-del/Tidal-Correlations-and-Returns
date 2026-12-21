import Tidal.Replica.Circuit
import Tidal.Circuit.Signs
import Tidal.Replica.Stretch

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

def Equal (s : Model) (p : Weaver.Point) :=
  ∀ e, Gauge.Ortho e → Optics.electric (s.rest p e) = Optics.magnetic (s.rest p e)

theorem Copy.real (h : Copy s r t x) :
    (s.scalar (r.site t x)).re = r.units s^4*(Rigidity.scalar r.o (t,r.angle x)).re := by
  rw [h.scalar,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem balanced (h : ∀ x, Copy s r t x) {θ : ℝ}
    (hz : (Rigidity.scalar r.o (t,θ)).re = 0) : Equal s (r.site t (r.label θ)) := by
  intro e he
  rw [← sub_eq_zero,(s.difference _ he),(h _).real,Reference.angle_label,hz,mul_zero]

theorem crossing (h : ∀ x, Copy s r t x) (hp : sin (r.angle x) = 0) :
    ∃ u v w : ℝ, x < u ∧ u < v ∧ v < w ∧ w < x+π/exp r.κ ∧
      Equal s (r.site t u) ∧ Equal s (r.site t w) ∧
      ∀ e, Gauge.Ortho e → Optics.electric (s.rest (r.site t v) e) <
        Optics.magnetic (s.rest (r.site t v) e) := by
  obtain ⟨u,v,w,h₁,h₂,h₃,h₄,hu,_,hv,_,hw,_⟩ := Circuit.traverse (h x).1 hp
  refine ⟨r.label u,r.label v,r.label w,?_,?_,?_,?_,balanced h hu,balanced h hw,fun e he => ?_⟩
  · rwa [← r.angle_order.lt_iff_lt,Reference.angle_label]
  · rwa [← r.angle_order.lt_iff_lt,Reference.angle_label,Reference.angle_label]
  · rwa [← r.angle_order.lt_iff_lt,Reference.angle_label,Reference.angle_label]
  · rw [← r.angle_order.lt_iff_lt,Reference.angle_label,Reference.angle,mul_add,
      mul_div_cancel₀ _ (exp_pos _).ne',← add_assoc]
    exact h₄
  rw [← sub_neg,s.difference _ he,(h _).real,Reference.angle_label]
  exact mul_neg_of_pos_of_neg (pow_pos (r.positive s) _) hv

end
end Tidal.Replica
