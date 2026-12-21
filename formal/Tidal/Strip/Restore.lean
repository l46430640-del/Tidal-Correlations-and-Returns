import Tidal.Strip.Unit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Disk
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {t r : ℝ} {e x : X} {R : Submodule ℝ X}
  {F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ} {L : ℝ → X → ι → ℂ}
  {ε : ℝ → ℝ} {u : ℝ → X → ι → ℂ}

def shrinkL (r : ℝ) (L : ℝ → X → ι → ℂ) (t : ℝ) (x : X) := L t (r • x)

def shrinkF (r : ℝ) (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ)
    (t : ℝ) (z : X × (ι → ℂ)) (v : ι → ℂ) := r⁻¹ • F t (r • z) v

def restore (r : ℝ) (u : ℝ → X → ι → ℂ) (t : ℝ) (x : X) := r • u t (r⁻¹ • x)

theorem half (hr : 0 < r) (hx : ‖x‖ < r/2) : ‖r⁻¹ • x‖ < 1/2 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr]
  linarith

/-- Scaling space and dependent variables by the same factor leaves
the derivative argument of the nonlinearity unchanged. -/
theorem restore_diff (hr : 0 < r) (h : DifferentiableAt ℂ (u t) (r⁻¹ • x)) :
    DifferentiableAt ℂ (restore r u t) x ∧
      fderiv ℂ (restore r u t) x e = fderiv ℂ (u t) (r⁻¹ • x) e := by
  have hi := (hasFDerivAt_id (𝕜 := ℂ) x).const_smul (r⁻¹)
  have hd := (h.hasFDerivAt.comp x hi).const_smul r
  refine ⟨hd.differentiableAt,?_⟩
  refine (congrArg (fun T : X →L[ℂ] (ι → ℂ) => T e) hd.fderiv).trans ?_
  change r • (fderiv ℂ (u t) (r⁻¹ • x)) (r⁻¹ • e) = _
  have he : (fderiv ℂ (u t) (r⁻¹ • x)) (r⁻¹ • e) =
      r⁻¹ • (fderiv ℂ (u t) (r⁻¹ • x)) e :=
    map_smul ((fderiv ℂ (u t) (r⁻¹ • x)).restrictScalars ℝ) _ _
  exact (congrArg (r • ·) he).trans (smul_inv_smul₀ hr.ne' _)

theorem Solution.restore (hu : Solution S (1/2) R e (shrinkL r L) (shrinkF r F) ε u)
    (hr : 0 < r) (hr' : r ≤ 1) :
    Solution S (r/2) R e L F ε (Strip.restore r u) := by
  have hd {t : ℝ} (ht : t ∈ S) {x : X} (hx : ‖x‖ < r/2) :=
    restore_diff (e := e) hr (hu.diff _ ht _ (half hr hx))
  constructor
  · have hc : Continuous (fun z : ℝ × X => (z.1,r⁻¹ • z.2)) :=
      continuous_fst.prodMk (continuous_const.smul continuous_snd)
    have hm : MapsTo (fun z : ℝ × X => (z.1,r⁻¹ • z.2))
        (S ×ˢ ball 0 (r/2)) (S ×ˢ ball 0 (1/2)) :=
      fun _ hz => ⟨hz.1,mem_ball_zero_iff.mpr (half hr (mem_ball_zero_iff.mp hz.2))⟩
    exact (continuousOn_const (c := r)).smul (hu.joint.comp hc.continuousOn hm)
  · exact fun _ ht _ hx => (hd ht hx).1
  · intro t ht x hx
    rw [(hd ht hx).2]
    have h := (hu.time t ht _ (half hr hx)).const_smul r
    simp only [shrinkL,shrinkF,Prod.smul_mk,smul_inv_smul₀ hr.ne',smul_add,
      ← mul_smul_comm] at h
    exact h
  · intro t ht x hx
    unfold Strip.restore
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans (hu.size _ ht _ (half hr hx))
  · intro t ht x hx hxr
    exact (hu.real _ ht _ (half hr hx) (R.smul_mem _ hxr)).smul r
  · intro b hb x hx
    rw [Strip.restore,hu.last b hb _ (half hr hx),smul_zero]

end
end Tidal.Strip
