import Tidal.Strip.Restore

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {t r : ℝ} {e x : X} {R : Submodule ℝ X}
  {F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ} {L : ℝ → X → ι → ℂ}
  {ε : ℝ → ℝ} {u : ℝ → X → ι → ℂ}
  {f g : ℝ → X → ℂ}

/-- Joint continuity (including the time endpoints), holomorphy on
each time slice, and reality on the indicated subspace. -/
structure RegularAt (S : Set ℝ) (R : Submodule ℝ X) (t : ℝ) (x : X)
    (f : ℝ → X → ℂ) : Prop where
  joint : ContinuousWithinAt (Function.uncurry f) (S ×ˢ univ) (t,x)
  diff : DifferentiableAt ℂ (f t) x
  real : x ∈ R → (f t x).im = 0

namespace RegularAt

theorem const {c : ℂ} (hc : c.im = 0) : RegularAt S R t x (fun _ _ => c) :=
  ⟨continuousWithinAt_const,differentiableAt_const _,fun _ => hc⟩

theorem add (hf : RegularAt S R t x f) (hg : RegularAt S R t x g) :
    RegularAt S R t x (fun s y => f s y + g s y) :=
  ⟨hf.joint.add hg.joint,hf.diff.add hg.diff, fun h => by simp [hf.real h,hg.real h]⟩

theorem sub (hf : RegularAt S R t x f) (hg : RegularAt S R t x g) :
    RegularAt S R t x (fun s y => f s y - g s y) :=
  ⟨hf.joint.sub hg.joint,hf.diff.sub hg.diff, fun h => by simp [hf.real h,hg.real h]⟩

theorem neg (hf : RegularAt S R t x f) :
    RegularAt S R t x (fun s y => -f s y) :=
  ⟨hf.joint.neg,hf.diff.neg, fun h => by simp [hf.real h]⟩

theorem mul (hf : RegularAt S R t x f) (hg : RegularAt S R t x g) :
    RegularAt S R t x (fun s y => f s y * g s y) :=
  ⟨hf.joint.mul hg.joint,hf.diff.mul hg.diff, fun h => by simp [hf.real h,hg.real h]⟩

theorem inv (hf : RegularAt S R t x f) (hne : f t x ≠ 0) :
    RegularAt S R t x (fun s y => (f s y)⁻¹) :=
  ⟨hf.joint.inv₀ hne,hf.diff.inv hne, fun h => by simp [Complex.inv_im,hf.real h]⟩

theorem exp (hf : RegularAt S R t x f) :
    RegularAt S R t x (fun s y => Complex.exp (f s y)) :=
  ⟨hf.joint.cexp,hf.diff.cexp,fun h => by simp [Complex.exp_im,hf.real h]⟩

theorem dilate (hf : RegularAt S R t (r • x) f) :
    RegularAt S R t x (fun s y => f s (r • y)) := by
  have hc : Continuous (fun z : ℝ × X => (z.1,r • z.2)) :=
    continuous_fst.prodMk (continuous_const.smul continuous_snd)
  have hm : MapsTo (fun z : ℝ × X => (z.1,r • z.2)) (S ×ˢ univ) (S ×ˢ univ) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  exact ⟨hf.joint.comp (x := (t,x)) (g := Function.uncurry f) (f := fun z : ℝ × X => (z.1,r • z.2)) hc.continuousWithinAt hm,
    hf.diff.comp (f := fun y => r • y) x (differentiableAt_id.const_smul r),
    fun hx => hf.real (R.smul_mem r hx)⟩

theorem scale (hf : RegularAt S R t x f) (r : ℝ) :
    RegularAt S R t x (fun s y => r • f s y) :=
  ⟨(continuousWithinAt_const (b := r)).smul hf.joint,hf.diff.const_smul r,fun h => by simp [hf.real h]⟩

end RegularAt

theorem within_unit (hr : 0 < r) (hx : x ∈ ball 0 1) : ‖r • x‖ < r := by
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hx)

theorem linear_real_scale {f : (ι → ℂ) → ι → ℂ} (hf : LinearJet f) (r : ℝ) :
    LinearJet (fun v => r • f v) := by
  simpa only [Complex.coe_smul] using hf.smul (r:ℂ)

end
end Tidal.Strip
