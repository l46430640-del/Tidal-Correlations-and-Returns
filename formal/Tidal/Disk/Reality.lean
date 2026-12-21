import Tidal.Disk.Transport

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {L : ℝ → X → ι → ℂ} {s t : ℝ} {x : X}

def IsReal (z : ι → ℂ) := ∀ i, (z i).im = 0

namespace IsReal

variable {z y : ι → ℂ}

omit [Fintype ι] in
theorem zero : IsReal (0 : ι → ℂ) := fun _ => rfl

omit [Fintype ι] in
theorem add (hz : IsReal z) (hy : IsReal y) : IsReal (z+y) :=
  fun i => by simp [hz i,hy i]

omit [Fintype ι] in
theorem neg (hz : IsReal z) : IsReal (-z) := fun i => by simp [hz i]

omit [Fintype ι] in
theorem sub (hz : IsReal z) (hy : IsReal y) : IsReal (z-y) :=
  fun i => by simp [hz i,hy i]

omit [Fintype ι] in
theorem smul (hz : IsReal z) (a : ℝ) : IsReal (a • z) :=
  fun i => by simp [hz i]

omit [Fintype ι] in
theorem mul (hz : IsReal z) (hy : IsReal y) : IsReal (z*y) :=
  fun i => by simp [Complex.mul_im,hz i,hy i]

omit [Fintype ι] in
theorem exp (hz : IsReal z) : IsReal (fun i => Complex.exp (z i)) := by
  intro i
  have he : ((z i).re : ℂ) = z i := by apply Complex.ext <;> simp [hz i]
  change (Complex.exp (z i)).im = 0
  rw [← he,Complex.exp_ofReal_im]

omit [Fintype ι] in
theorem closed : IsClosed {z : ι → ℂ | IsReal z} := by
  simp only [IsReal, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq
    (Complex.continuous_im.comp (continuous_apply i)) continuous_const

theorem integral {f : ℝ → ι → ℂ} {μ : Measure ℝ} (hi : Integrable f μ)
    (hr : ∀ᵐ t ∂μ, IsReal (f t)) : IsReal (∫ t, f t ∂μ) := by
  intro i
  let A : (ι → ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.proj i)
  change A _ = 0
  rw [← A.integral_comp_comm hi]
  exact integral_eq_zero_of_ae (hr.mono fun _ h => h i)

theorem direction {f : X → ι → ℂ} {e : X} {U : Set X} {R : Submodule ℝ X}
    (hx : x ∈ U) (hr : x ∈ R) (he : e ∈ R) (ho : IsOpen U)
    (hd : DifferentiableAt ℂ f x) (hf : ∀ y ∈ U, y ∈ R → IsReal (f y)) :
    IsReal (fderiv ℂ f x e) := by
  let l (r : ℝ) := x + r • e
  have hl : HasDerivAt l e 0 := by
    simpa only [one_smul,l] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h0 : l 0 = x := by simp [l]
  have hd' : HasDerivAt (f ∘ l) (fderiv ℂ f x e) 0 := by
    have hd'' : HasFDerivAt f (fderiv ℂ f x) (l 0) := h0.symm ▸ hd.hasFDerivAt
    exact (hd''.restrictScalars ℝ).comp_hasDerivAt 0 hl
  apply closed.mem_of_tendsto hd'.tendsto_slope_zero
  filter_upwards [hl.continuousAt.continuousWithinAt.eventually
    (ho.eventually_mem (h0.symm ▸ hx))] with r h
  simp only [Function.comp_apply,zero_add,h0]
  exact ((hf _ h (R.add_mem hr (R.smul_mem r he))).sub (hf _ hx hr)).smul _

end IsReal

end
end Tidal.Disk
