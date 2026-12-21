import Tidal.Jets.Prescription

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ}
  {R : Set P} {c h : ℕ → ℂ × P → ℂ} {m i : ℕ}

/-- A real parameter slice. Spatial differentiation preserves reality
along the whole real line on this slice. -/
def RealOn (R : Set P) (f : ℂ × P → ℂ) : Prop :=
  ∀ x : ℂ × P, x.1.im = 0 → x.2 ∈ R → (f x).im = 0

namespace RealOn

section Algebra
omit [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem zero (R : Set P) : RealOn R (0 : ℂ × P → ℂ) := fun _ _ _ => rfl

theorem add (hf : RealOn R f) (hg : RealOn R g) : RealOn R (f+g) :=
  fun z hz hp => by simp [hf z hz hp,hg z hz hp]

theorem sub (hf : RealOn R f) (hg : RealOn R g) : RealOn R (f-g) :=
  fun z hz hp => by simp [hf z hz hp,hg z hz hp]

theorem mul (hf : RealOn R f) (hg : RealOn R g) : RealOn R (f*g) :=
  fun z hz hp => by simp [hf z hz hp,hg z hz hp]

theorem div (hf : RealOn R f) (hg : RealOn R g) : RealOn R (f/g) :=
  fun z hz hp => by simp [Complex.div_im,hf z hz hp,hg z hz hp]

theorem primitive (hf : RealOn R f) : RealOn R (Jets.primitive f) := by
  intro z hz hp
  unfold Jets.primitive
  by_cases h : IntervalIntegrable (fun t => density f t z) volume 0 1
  · change Complex.imCLM (∫ t in (0:ℝ)..1, density f t z) = 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm h]
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume))
    apply intervalIntegral.integral_congr
    intro t _
    have ht := hf (along t z) (by simp [along,hz]) hp
    change (z.1 * f (along t z)).im = 0
    simp [hz,ht]
  · rw [intervalIntegral.integral_undef h]; rfl

theorem extend (hf : RealOn R f) (hg : RealOn R g) : RealOn R (Jets.extend f g) :=
  fun z hz hp => by
    rw [Jets.extend,Complex.add_im,hf (0,z.2) rfl hp,hg.primitive z hz hp,add_zero]

end Algebra

theorem spatial (hf : RealOn R f) : RealOn R (D (axis P) f) := by
  intro x hx hp
  unfold D
  by_cases hd : DifferentiableAt ℂ f x
  · let l (r : ℝ) := x + r • axis P
    have hl : HasDerivAt l (axis P) 0 := by
      simpa only [one_smul,l] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis P)).const_add x
    have h0 : l 0 = x := by simp [l]
    have hd' : HasDerivAt (f ∘ l) (fderiv ℂ f x (axis P)) 0 := by
      have h : HasFDerivAt f (fderiv ℂ f x) (l 0) := h0.symm ▸ hd.hasFDerivAt
      exact (h.restrictScalars ℝ).comp_hasDerivAt 0 hl
    have hc : IsClosed {y : ℂ | y.im = 0} :=
      isClosed_eq Complex.continuous_im continuous_const
    apply hc.mem_of_tendsto hd'.tendsto_slope_zero
    filter_upwards with r
    have hr := hf (l r) (by simp [l,axis,hx])
      (by simpa [l,axis] using hp)
    simp [h0,hr,hf x hx hp]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem iterate (hf : RealOn R f) (n : ℕ) : RealOn R ((D (axis P))^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.spatial

end RealOn

end
end Tidal.Jets
