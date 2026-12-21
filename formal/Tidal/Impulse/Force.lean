import Tidal.Impulse.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing

def cost (M : ℝ) :=
  2*M*liftL M+2*M*liftM M+2*M*liftN M+exp 1*(4*M^2)+exp 3*M*liftK M

theorem cost_nonneg (h : 1 ≤ M) : 0 ≤ cost M := by
  unfold cost liftN liftM liftL liftK expBound
  positivity

theorem five {L N J W V p : ℝ} (hl : 0 ≤ L) (hn : 0 ≤ N) (hj : 0 ≤ J) (hw : 0 ≤ W)
    (hv : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    L*a+N*a+J*a+W*a*p+V*b ≤ (L+N+J+W+V)*(a+b)*(1+p) := by
  have he := mul_le_mul_of_nonneg_left (show a ≤ a+b from le_add_of_nonneg_right hb)
    (by positivity : 0 ≤ L+N+J+W)
  have hf := mul_le_mul_of_nonneg_right he hp
  have hg := mul_le_mul_of_nonneg_left (show b ≤ a+b from le_add_of_nonneg_left ha) hv
  linarith only [he,hf,hg,mul_nonneg hw ha, mul_nonneg (mul_nonneg
    (by positivity : 0 ≤ L+N+J) ha) hp,mul_nonneg (mul_nonneg hv (add_nonneg ha hb)) hp]

theorem Slip.force (h : Slip g o κ c θ t x E) (hl : Limit o κ c M) (hm : Fixed m M)
    (hg : Quadrature.Solution P g) (ρ : ℝ) :
    |(metric g m).force (clock o κ t,x) ρ| ≤
      cost M*(radius o κ t*o.h t+o.φ t/o.n t)*(1+|ρ|) := by
  obtain ⟨hl',hm',hk⟩ := h.gradients hl hm hg
  apply (Form.estimate ((valid hg hm.twist).positive _) _).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add hl' hm') hk)
    (mul_le_mul_of_nonneg_right (h.gradient hl hg) (abs_nonneg ρ))) (h.push hl hm)).trans
  have he := (div_pos (o.φpos h.active) (o.npos h.active)).le
  have ha := (mul_pos (radius_pos o κ t) (o.hpos h.active)).le
  have := hl.one
  exact five (by unfold liftL expBound; positivity) (by unfold liftM liftL expBound; positivity)
    (by unfold liftN liftK expBound; positivity) (by positivity) (by unfold liftK; positivity)
    ha he (abs_nonneg _)

end
end Tidal.Impulse
