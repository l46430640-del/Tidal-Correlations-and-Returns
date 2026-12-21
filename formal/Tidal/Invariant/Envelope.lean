import Tidal.Invariant.Tick
import Tidal.Returns.Uniform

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

/-- The growing factor is uniform over all frequencies and initial
states in a compact set disjoint from the zero-wave locus. -/
theorem stretched (hS : IsCompact S) (he : ∀ p ∈ S, Flux.Active p.2) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ M : ℝ, ∀ᶠ T in atTop,
      ∀ (r : Reference) (b t : ℝ), r.o.a ≤ b → (r.κ,chart r.o b) ∈ S →
      r.o.a ≤ t → r.clock t = T →
      3 ≤ r.o.amp t ∧ T*r.o.h t ≤ C ∧ M*exp (c*√T) ≤ gain (r.o.amp t) := by
  obtain ⟨a,ha,C,hC,A,hA,hb⟩ := Returns.two_sided hS he
  let c := √(a/C)/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,C,hC,fun M => ?_⟩
  have hx : Tendsto (fun T => exp (c*√T)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop A,hx.eventually (eventually_ge_atTop (max 4 (16*M)))]
    with T hT hu r b t hf hp ht hv
  obtain ⟨hu₀,hu₁⟩ := max_le_iff.mp hu
  have hT₀ := hA.trans_le hT
  have hh := hb r.o r.κ b t hf hp ht (hT.trans_eq hv.symm)
  dsimp only at hh
  rw [show Landing.clock r.o r.κ t = T from hv] at hh
  have hl : c*√T+c*√T ≤ Mild.span r.o t := by
    refine le_trans ?_ hh.1
    unfold c
    rw [← two_mul,← mul_assoc,mul_div_cancel₀ _ two_ne_zero,← sqrt_mul (by positivity),
      div_mul_eq_mul_div]
    gcongr
    linarith
  have hd : exp (c*√T)*exp (c*√T) ≤ 2*√(r.o.amp t) := by
    have h := exp_le_exp.mpr hl
    rw [exp_add] at h
    refine h.trans_eq ?_
    apply (sq_eq_sq₀ (exp_pos _).le (by positivity)).mp
    rw [← exp_nat_mul,mul_pow,sq_sqrt (r.o.amp_pos ht).le]
    norm_num [Mild.span_eq ht]
  have hk : 3 ≤ r.o.amp t := by
    have hw : 2 ≤ √(r.o.amp t) := by
      linarith only [hd,mul_le_mul hu₀ hu₀ (by norm_num) (exp_pos _).le]
    linarith only [sq_sqrt (r.o.amp_pos ht).le,
      pow_le_pow_left₀ (by norm_num) hw 2]
  refine ⟨hk,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp hh.2.2.2.2,r.o.hpos ht]
  · linarith only [mul_le_mul_of_nonneg_right hu₁ (exp_pos (c*√T)).le,hd,
      high ((by norm_num : (1:ℝ) ≤ 3).trans hk)]

end
end Tidal.Invariant
