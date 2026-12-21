import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {U : Set X} {f g : X → E} {x : X} {r M R : ℝ}

theorem along (x v : X) (z : ℂ) :
    HasDerivAt (fun w : ℂ => x + w • v) v z := by
  simpa using ((hasDerivAt_id' z).smul_const v).const_add x

/-- The operator norm has the same Cauchy bound in any complex dimension. -/
theorem cauchy (hr : 0 < r) (hm : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ sphere x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hm hr.le)
  intro v hv
  let l (z : ℂ) := x + z • v
  have he (z : ℂ) : dist (l z) x = dist z 0 := by
    simp [l, dist_eq_norm, norm_smul, hv]
  have hd : DifferentiableOn ℂ (f ∘ l) (closedBall 0 r) := by
    intro z hz
    have hz' := hf (l z) (by rwa [mem_closedBall, he])
    exact (hz'.comp z (along x v z).differentiableAt).differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball Subset.rfl)
    (fun z hz => hb (l z) (by rwa [mem_sphere, he]))
  have h0 : DifferentiableAt ℂ f (l 0) := hf _ (by rw [mem_closedBall, he, dist_self]; exact hr.le)
  rw [(h0.hasFDerivAt.comp_hasDerivAt 0 (along x v 0)).deriv] at h
  simpa only [l, zero_smul, add_zero] using h

theorem cauchy_ball (hr : 0 < r) (hm : 0 ≤ M) (h : ‖x‖ + r < R)
    (hf : ∀ y ∈ ball (0:X) R, DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ ball (0:X) R, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  have hs : closedBall x r ⊆ ball (0:X) R := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    exact (norm_le_norm_sub_add y x).trans_lt (by
      rw [mem_closedBall, dist_eq_norm] at hy
      linarith)
  exact cauchy hr hm (fun _ hy => hf _ (hs hy))
    fun _ hy => hb _ (hs (sphere_subset_closedBall hy))

theorem cauchy_lip (hm : 0 ≤ M)
    (hf : ∀ y ∈ ball (0:X) 1, DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ ball (0:X) 1, ‖f y‖ ≤ M)
    {a b : X} (ha : ‖a‖ ≤ 1/2) (hb' : ‖b‖ ≤ 1/2) :
    ‖f a - f b‖ ≤ 4 * M * ‖a - b‖ := by
  let := NormedSpace.restrictScalars ℝ ℂ X
  refine (convex_closedBall (0:X) (1/2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun _ hy => hf _ (closedBall_subset_ball (by norm_num) hy)) ?_
    (by rwa [mem_closedBall, dist_zero_right]) (by rwa [mem_closedBall, dist_zero_right])
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  convert cauchy_ball (by norm_num : (0:ℝ) < 1/4) hm (by linarith : ‖y‖ + 1/4 < 1) hf hb using 1
  ring

variable [CompleteSpace E]

/-- Uniform convergence on an open set gives complex Fréchet differentiability.
The proof applies the one-dimensional estimate on translated complex lines. -/
theorem uniform_holo {F : ℕ → X → E} (ho : IsOpen U)
    (hd : ∀ n, ∀ y ∈ U, DifferentiableAt ℂ (F n) y)
    (ht : TendstoUniformlyOn F f atTop U) (hx : x ∈ U) :
    DifferentiableAt ℂ f x := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hp : 0 < r/2 := by positivity
  have hi : ball x (r/2) ⊆ U := (ball_subset_ball (by linarith : r/2 ≤ r)).trans hs
  let D (n : ℕ) := fderiv ℂ (F n)
  have hc : UniformCauchySeqOn D atTop (ball x (r/2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hn⟩ := Metric.uniformCauchySeqOn_iff.mp ht.uniformCauchySeqOn
      (ε/2 * (r/2)) (by positivity)
    refine ⟨N, fun m hm n hn' y hy => ?_⟩
    have hsub : closedBall y (r/2) ⊆ U := by
      intro z hz
      apply hs
      rw [mem_ball] at hy ⊢
      rw [mem_closedBall] at hz
      linarith [dist_triangle z y x]

    rw [dist_eq_norm_sub, show D m y - D n y = fderiv ℂ (F m - F n) y from
      (fderiv_sub (hd _ _ (hi hy)) (hd _ _ (hi hy))).symm]
    refine (cauchy hp (by positivity : 0 ≤ ε/2 * (r/2))
      (fun z hz => (hd m _ (hsub hz)).sub (hd n _ (hsub hz))) ?_).trans_lt ?_
    · intro z hz
      rw [Pi.sub_apply, ← dist_eq_norm_sub]
      exact (hn m hm n hn' z (hsub (sphere_subset_closedBall hz))).le
    · rw [mul_div_cancel_right₀ _ hp.ne']
      linarith
  let G (y : X) := atTop.limUnder (fun n => D n y)
  have hu : TendstoUniformlyOn D G atTop (ball x (r/2)) :=
    hc.tendstoUniformlyOn_of_tendsto fun y hy =>
      tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (hc.cauchy_map hy))
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hu
    (fun n y hy => (hd n y (hi hy)).hasFDerivAt)
    (fun _ hy => ht.tendsto_at (hi hy)) (mem_ball_self hp)).differentiableAt

end
end Tidal.Disk
