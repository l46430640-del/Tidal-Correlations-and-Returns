import Tidal.Invariant.Envelope

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Invariant
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped ContDiff Classical
variable {o : Orbit} {n m p J W H E φ A B C F x y t θ : ℝ} {z : ℂ}

open Weaver Geometry Replica
variable {s : Model} {r : Reference} {e : Axis → Boost.Four} {p : Point}

open Turn.State
variable {S : Set (ℝ × State)}

/-- Compact families of radial data. The estimates apply pointwise to
a normal in any region on which the future in area time is radial. -/
theorem family (hS : IsCompact S) (he : ∀ p ∈ S, Flux.Active p.2) :
    ∃ c > (0:ℝ), ∃ a > (0:ℝ), ∀ M > (0:ℝ), ∀ᶠ T in atTop,
      ∀ (s : Model) (r : Reference) (b t x : ℝ), r.o.a ≤ b → (r.κ,chart r.o b) ∈ S →
      r.clock t = T → Along s r t x →
      a*strength s r*T^2 ≤ Model.R (T,x)^6*‖s.scalar (T,x)‖ ∧
      M*r.units s^4*exp (c*√T)*T^8 ≤ reading s T x := by
  obtain ⟨c,hc,C,hC,hh⟩ := stretched hS he
  refine ⟨c,hc,1/(64*C^2),by positivity,fun M hM => ?_⟩
  filter_upwards [hh (4*3^7*C^8*M),eventually_ge_atTop 0] with T hu hT s r b t x hb hx hv hp
  subst T
  have ht := hp t le_rfl
  obtain ⟨hd,hh',he'⟩ := hu r b t hb hx ht.1 rfl
  have h₀ := mul_nonneg hT (r.o.hpos ht.1).le
  constructor
  · have hj : strength s r ≤
        64*r.o.h t^2*Model.R (r.clock t,x)^6*‖s.scalar (r.clock t,x)‖ :=
      (physical ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor_le ht.1 hd) (by positivity)) (norm_nonneg _))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg (r.clock t)),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hh' 2)
        (show 0 ≤ Model.R (r.clock t,x)^6*‖s.scalar (r.clock t,x)‖ by positivity)]
  · apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)*3^7*r.o.h t^8 from
      mul_pos (by norm_num) (pow_pos (r.o.hpos ht.1) 8))
    linarith only [proper hp,mul_le_mul_of_nonneg_left he' (show 0 ≤ r.units s^4 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hh' 8)
        (show 0 ≤ M*r.units s^4*exp (c*√(r.clock t)) by positivity)]

end
end Tidal.Invariant
