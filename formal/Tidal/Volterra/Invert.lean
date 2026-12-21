import Tidal.Volterra.Damping

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem reverse [CompleteSpace E] (A : Trajectory (E →L[ℝ] E)) :
    ∃ e : Trajectory E ≃L[ℝ] Trajectory E,
      (e : Trajectory E →L[ℝ] Trajectory E) = 1-integral*operator A := by
  let k := ‖A‖+1
  have hp : 0 < k := add_pos_of_nonneg_of_pos (norm_nonneg A) one_pos
  have hh : ‖damped A k‖ < 1 := (gain A hp).trans_lt ((div_lt_one hp).mpr
    (lt_add_one ‖A‖))
  let u : (Trajectory E →L[ℝ] Trajectory E)ˣ := ⟨scale k,scale (-k),undo k,redo k⟩
  refine ⟨ContinuousLinearEquiv.ofUnit (u * Units.oneSub (damped A k) hh * u⁻¹),?_⟩
  change scale k * (1 - scale (-k) * (integral * operator A) * scale k) * scale (-k) = _
  rw [mul_sub,mul_one,← mul_assoc,← mul_assoc,undo,one_mul,sub_mul,undo,mul_assoc,undo,mul_one]

theorem invert [CompleteSpace E] {G : E → F} {X : E}
    (hg : ContDiffAt ℝ ∞ G X) (hd : ∃ e : E ≃L[ℝ] F, HasFDerivAt G (e : E →L[ℝ] F) X) :
    ∃ H : F → E, H (G X) = X ∧ ContDiffAt ℝ ∞ H (G X) ∧
      ∀ᶠ y in 𝓝 (G X), G (H y) = y := by
  obtain ⟨e,he⟩ := hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let W := hg.toOpenPartialHomeomorph G he hn
  refine ⟨hg.localInverse he hn,hg.localInverse_apply_image he hn,hg.to_localInverse he hn,?_⟩
  have hm : G X ∈ W.target := hg.image_mem_toOpenPartialHomeomorph_target he hn
  exact (W.open_target.eventually_mem hm).mono fun _ hy => W.right_inv hy

end
end Tidal.Volterra
