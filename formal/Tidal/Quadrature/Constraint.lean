import Tidal.Quadrature.Record

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Quadrature
noncomputable section
open scoped NNReal

open Real Weaver AreaWave Evolve
open scoped ContDiff ENat
variable {A P x : ℝ} {f : Row} {U : Set ℝ} {p : Point} {g : World}

namespace World

/-- The unscaled momentum residual on a slice.  No spatial constraint is imposed. -/
def defect (g : World) (p : Point) := (g.record p.1).constraint p.2

theorem factorized (hb : DifferentiableAt ℝ (b g.v) p)
    (hf : DifferentiableAt ℝ g.f p) (ht : ang g.f p = y g.v p/a g.v p) :
    g.defect p = exp (-p.1-2*l g.v p)*constraint g.v p := by
  have hd : 2*deriv (g.record p.1).d p.2 = ang (b g.v) p := by
    have hm : HasDerivAt (g.record p.1).d ((ang (b g.v) p+0)/2) p.2 :=
      ((angular hb).add (hasDerivAt_const p.2 (log 2))).div_const 2
    rw [hm.deriv]; ring
  have hF : deriv ((g.record p.1).p .f) p.2 = y g.v p/a g.v p := (angular hf).deriv.trans ht
  have hc : exp (-p.1-2*l g.v p) = g.density p / a g.v p := by
    rw [density,ell,a,← exp_sub]; congr 1; ring
  have hk : exp (-g.f p)*exp (p.1+g.f p) = exp p.1 := by rw [← exp_add]; ring_nf
  have he : exp p.1 * a g.v p * g.density p = 1 := by
    rw [← g.light,mul_assoc,div_mul_cancel₀ _ (g.pos _).ne',← exp_add,add_neg_cancel,exp_zero]
  rw [defect,Collar.Piece.constraint,hd,hF,hc]
  change g.density p * (ang (b g.v) p+w g.v p*(y g.v p/a g.v p)) +
    g.density p*exp (-g.f p)*z g.v p*(g.density p*exp (p.1+g.f p)*u g.v p) = _
  have := a_pos g.v p
  unfold constraint J
  field_simp
  rw [← hk] at he
  linear_combination g.density p*u g.v p*z g.v p*he

theorem conserved (hb : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (b g.v) q)
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g.f q)
    (ht : ∀ᶠ q in 𝓝 p, ang g.f q = y g.v q/a g.v q)
    (hl : Along p T (l g.v) (d g.v p-1))
    (hr : Along p T (constraint g.v) ((2*d g.v p-1)*constraint g.v p)) :
    Along p T g.defect 0 := by
  have he : Along p T (fun q => exp (-q.1-2*l g.v q)*constraint g.v q) 0 := by
    apply (((Along.radius p T).neg.sub (hl.scale 2)).exp.mul hr).eq
    ring
  have hu : Tendsto (line p T) (𝓝 0) (𝓝 p) := by
    simpa only [line_zero] using (line_diff p T).continuousAt.tendsto
  apply HasDerivAt.congr_of_eventuallyEq he
  filter_upwards [hu.eventually hb,hu.eventually hf,hu.eventually ht] with t hb hf ht
  exact factorized hb hf ht

theorem propagation (h : Slab f U g.v) (hp : p.1 ∈ U)
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g.f q)
    (ht : ∀ᶠ q in 𝓝 p, ang g.f q = y g.v q/a g.v q) :
    Along p T g.defect 0 := by
  refine conserved ?_ hf ht (h.Tl hp) (h.residual hp)
  exact (continuous_fst.continuousAt.eventually (h.region.mem_nhds hp)).mono
    fun _ hq => (h.sm_b hq).differentiableAt (by simp)

end World

end
end Tidal.Quadrature
