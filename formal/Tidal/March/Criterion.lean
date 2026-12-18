import Tidal.March.Continuation

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Controlling the state and the derivative of the characteristic
speeds suffices, even without a bound for the full spatial derivative. -/

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι} {u : Field ι}
  {A t P B : ℝ} {U : Set ℝ} {p : Plane}

theorem commute (h : ContDiffAt ℝ ∞ u p) : dt (dx u) p = dx (dt u) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dt dx
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) (1,0) (0,1)

theorem Run.first (h : Run E P A f U u) (hp : p.1 ∈ U) :
    dt (dx u) p + E.V (u p)*dx (dx u) p =
    fderiv ℝ E.F (u p) (dx u p) - dx (E.V ∘ u) p * dx u p := by
  have he : dt u =ᶠ[𝓝 p] E.F ∘ u - (E.V ∘ u)*dx u :=
    (continuous_fst.continuousAt.eventually (h.region.mem_nhds hp)).mono fun y hy =>
      h.flow hy
  have hF := E.force.differentiable (by simp) (u p)
  have hV := E.velocity.differentiable (by simp) (u p)
  have hd := h.toSolves.d hp
  have hx := (h.toSolves.dx_smooth hp).differentiableAt (by simp)
  rw [commute (h.smooth hp)]
  change fderiv ℝ (dt u) p (0,1) + _ = _
  rw [he.fderiv_eq,fderiv_sub (hF.comp _ hd) ((hV.comp _ hd).mul hx),
    fderiv_comp _ hF hd,fderiv_mul (hV.comp _ hd) hx]
  change fderiv ℝ E.F (u p) (dx u p) -
    (E.V (u p)*dx (dx u) p + dx u p*dx (E.V ∘ u) p) + _ = _
  rw [mul_comm (dx u p)]
  abel

def Controlled (E : Law ι) (P A : ℝ) (f : Row ι) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U u}, Run E P A f U u → ∀ t ∈ U, |t-A| ≤ R →
      ∀ x, ‖u (t,x)‖ ≤ C ∧ ‖dx (E.V ∘ u) (t,x)‖ ≤ C

theorem Run.init_grad (h : Run E P A f U u) (s : Start f B P) (x : ℝ) :
    ‖dx u (A,x)‖ ≤ B := by
  have he := s.small 1 le_rfl x
  rw [iteratedDeriv_one,← h.initial,(h.toSolves.spatial h.start x).deriv] at he
  exact he

theorem distance {s : ℝ} (h : s ∈ uIcc A t) : |s-A| ≤ |t-A| := by
  rw [abs_le]
  rcases mem_uIcc.mp h with h|h <;>
    constructor <;> linarith [h.1,h.2,le_abs_self (t-A),neg_le_abs (t-A),abs_nonneg (t-A)]

theorem derivative_bound (s : Start f B P) (h : Controlled E P A f) : Bounded E P A f := by
  intro R hR
  obtain ⟨C,hC,hc⟩ := h R hR
  obtain ⟨K,hK,hk⟩ := ball_bound ((E.force.fderiv_right (m := ∞) (by simp)).continuous) C
  have h₀ : 0 ≤ B := by linarith [s.size]
  have h₁ : 0 ≤ K+C := by linarith
  refine ⟨max C (B*exp ((K+C+1)*R)),hC.trans (le_max_left _ _),
    fun {U u} a t ht hr x => ⟨((hc a t ht hr x).1.trans (le_max_left _ _)),?_⟩⟩
  have hi := a.interval.uIcc_subset a.start ht
  have hg : Grows (dx u) A t P 0 (K+C) := by
    refine ⟨fun _ hq => (a.toSolves.dx_smooth (hi hq)).differentiableAt (by simp),
      fun _ hq => a.toSolves.period_dx (hi hq),fun q hq i => ⟨E.V (u q) i,?_⟩⟩
    have hb := hc a q.1 (hi hq) ((distance hq).trans hr) q.2
    rw [← Real.norm_eq_abs,zero_add,add_mul]
    apply (norm_le_pi_norm (dt (dx u) q + E.V (u q)*dx (dx u) q) i).trans
    rw [a.first (hi hq)]
    exact (norm_sub_le _ _).trans (add_le_add
      (((fderiv ℝ E.F (u q)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hk _ hb.1) (norm_nonneg _))) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _))))
  have hh := growth hg s.period le_rfl h₁ h₀ (a.init_grad s) x
  simp only [zero_add] at hh
  exact hh.trans (le_trans (by gcongr) (le_max_right _ _))

theorem global_solution (hs : ContDiff ℝ ∞ f) (hP : 0 < P) (hp : Function.Periodic f P)
    (h : Controlled E P A f) : ∃ u, Run E P A f univ u := by
  obtain ⟨_,s⟩ := prepare hs hP hp
  exact continuation s (derivative_bound s h)

end
end Tidal.March
