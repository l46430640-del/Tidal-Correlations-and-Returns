import Tidal.Snapshot.Reading
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

theorem full_turn (hp : exp κ*d = 2*π) :
    Circuit.turn (exp κ*x) = Circuit.turn (exp κ*y) ↔ (x : AddCircle d) = (y : AddCircle d) := by
  conv_rhs => rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  rw [Circuit.turn,Circuit.turn,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul]
  constructor
  · intro h
    have h₁ := congrArg Complex.im h
    simp [-Complex.ofReal_exp] at h₁
    apply mul_left_cancel₀ (exp_pos κ).ne'
    rw [mul_left_comm, hp]
    linarith only [h₁]
  intro h
  apply Complex.ext <;> simp [-Complex.ofReal_exp]
  rw [← hp]
  linear_combination -exp κ*h

theorem event (h : Returns.Initial g o κ c θ) :
    let a := decode (g.physical (T,x))
    let b := decode (g.physical (U,y))
    (a.clock = b.clock ∧ a.bearing = b.bearing) ↔ T = U ∧ (x : AddCircle g.P) = (y : AddCircle g.P) := by
  dsimp only
  obtain ⟨q,hq,he⟩ := slice h T
  obtain ⟨_,_,hu⟩ := slice h U
  have ht : (decode (g.physical (T,x))).clock = (decode (g.physical (U,y))).clock ↔ T = U := by
    rw [(he x).1,(hu y).1,mul_right_inj' (pow_ne_zero _ g.positive.ne'),Real.exp_eq_exp,
      mul_right_inj' (by norm_num : (4:ℝ) ≠ 0)]
  rw [ht]
  refine and_congr_right fun e => ?_
  subst U
  rw [(he x).2,(he y).2,mul_right_inj' (norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)),
    full_turn h.period]

theorem onto (h : Returns.Initial g o κ c θ) (hv : 0 < v) (hz : ‖z‖ = 1) :
    ∃ T x : ℝ, (decode (g.physical (T,x))).clock = v ∧
      (decode (g.physical (T,x))).bearing = z := by
  let T := log (v/g.K^2)/4
  have hk := g.positive
  have ht : g.K^2*exp (4*T) = v := by
    rw [show 4*T = log (v/g.K^2) from mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      exp_log (by positivity),mul_div_cancel₀ _ (by positivity)]
  obtain ⟨q,hq,he⟩ := slice h T
  let x := Complex.arg (z/q)/exp κ
  have hx : Circuit.turn (exp κ*x) = z/q := by
    rw [show exp κ*x = Complex.arg (z/q) from mul_div_cancel₀ _ (exp_pos κ).ne']
    simpa only [norm_div,hz,hq,div_one,Complex.ofReal_one,one_mul] using!
      Complex.norm_mul_exp_arg_mul_I (z/q)
  refine ⟨T,x,(he x).1.trans ht,?_⟩
  rw [(he x).2,hx,mul_div_cancel₀ _ (norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero))]

theorem separation (h : Returns.Initial g o κ c θ)
    (he : g.physical (T,x) = g.physical (U,y)) :
    T = U ∧ (x : AddCircle g.P) = (y : AddCircle g.P) := by
  apply (event h).mp
  rw [he]
  exact ⟨rfl,rfl⟩

end
end Tidal.Snapshot
