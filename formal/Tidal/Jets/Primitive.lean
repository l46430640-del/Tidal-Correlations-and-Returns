import Tidal.Jets.Line

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ} [FiniteDimensional ℂ P]

theorem differentiate_primitive
    (hg : ∀ z ∈ ball (0,p) r, DifferentiableAt ℂ g z) (hx : x ∈ ball (0,p) r) :
    DifferentiableAt ℂ (primitive g) x ∧ D (axis P) (primitive g) x = g x := by
  have hc : ContinuousOn (Function.uncurry (density g)) (Icc 0 1 ×ˢ ball (0,p) r) := by
    have hgc : ContinuousOn g (ball (0,p) r) :=
      fun _ h => (hg _ h).continuousAt.continuousWithinAt
    exact continuousOn_snd.fst.mul (hgc.comp (((Complex.continuous_ofReal.comp
      continuous_fst).mul continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
        (fun _ h => within h.1 h.2))
  obtain ⟨hd,hi⟩ := Disk.deriv_integral isClosed_Icc isOpen_ball zero_le_one Subset.rfl hc
    (fun s hs y hy => diff_density (hg _ (within hs hy))) hx

  let E := ContinuousLinearMap.apply ℂ ℂ (axis P)
  have hD : IntervalIntegrable (fun s => D (axis P) (density g s) x) volume 0 1 :=
    ⟨E.integrable_comp hi.1,E.integrable_comp hi.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => (s:ℂ) * g (along s x))
    (fun s hs => radial (hg _ (within (by rwa [uIcc_of_le zero_le_one] at hs) hx))) hD
  refine ⟨hd.differentiableAt, ?_⟩
  change E (fderiv ℂ (fun y => ∫ s in (0:ℝ)..1, density g s y) x) = _
  rw [hd.fderiv, ← E.intervalIntegral_comp_comm hi]
  exact he.trans (by simp [along])

theorem extend_diff
    (hf : ∀ z ∈ ball (0,p) r, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ ball (0,p) r, DifferentiableAt ℂ g z) (hx : x ∈ ball (0,p) r) :
    DifferentiableAt ℂ (extend f g) x ∧ D (axis P) (extend f g) x = g x := by
  let pr := fun z : ℂ × P => ((0:ℂ),z.2)
  have hpr : DifferentiableAt ℂ pr x := (differentiableAt_const _).prodMk differentiableAt_snd
  have h₀ := hf (pr x) (by
    simpa [pr,along] using within (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hx)
  have h₁ := h₀.comp x hpr
  have h₂ := differentiate_primitive hg hx
  have hp : fderiv ℂ pr x (axis P) = 0 := by
    unfold pr
    rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const _) differentiableAt_snd,
      fderiv_snd]
    simp [axis]
  refine ⟨h₁.add h₂.1,?_⟩
  change fderiv ℂ (f ∘ pr + primitive g) x (axis P) = _
  rw [fderiv_add h₁ h₂.1,fderiv_comp x h₀ hpr,add_apply,ContinuousLinearMap.comp_apply,
    hp,map_zero,zero_add]
  exact h₂.2

theorem integration (p : P) : Integrator (axis P) (0,p) extend := by
  have he {f g : ℂ × P → ℂ} (hf : Local (0,p) f) (hg : Local (0,p) g) :
      ∀ᶠ x in 𝓝 ((0:ℂ),p), DifferentiableAt ℂ (extend f g) x ∧
        D (axis P) (extend f g) x = g x := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.and hg)
    filter_upwards [ball_mem_nhds (0,p) hr] with x hx
    exact extend_diff (fun _ hz => (hs hz).1) (fun _ hz => (hs hz).2) hx
  exact ⟨fun _ _ => center _ _ _, fun hf hg => (he hf hg).mono fun _ h => h.1,
    fun hf hg => (he hf hg).mono fun _ h => h.2⟩

end
end Tidal.Jets
