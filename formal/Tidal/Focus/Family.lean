import Tidal.Focus.Perturb

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}
variable {F G : Field} {X : ℝ → V}
variable {s : Strip} {i j : I} {M : ℝ}
variable {U W Z Y : ℝ → V} {e j₀ : ℝ}

namespace Strip

/-- The spatial path follows the varied control, with a freely chosen
infinitesimal displacement of the initial foot. -/
structure Varies (s : Strip) (x : V) (e : ℝ) (U X : ℝ → V) : Prop where
  initial : X 0 = x
  smooth : ContDiffAt ℝ ∞ X 0
  satisfy : ∀ᶠ l in 𝓝 (0:ℝ), X l = fixed (x 0+l*e) + integral (s.C.onPath (X l)*U l)

theorem vary (h : Rate x (s.C.onPath x*U 0)) (hu : ContDiff ℝ ∞ U) (e : ℝ) :
    ∃ X, s.Varies x e U X := by
  obtain ⟨X,hX,h₀,hs⟩ := implicit hu s.C (x 0) e x
  refine ⟨X,hX,h₀,?_⟩
  have he : increment (x 0) e U s.C (0,x) = 0 := by
    unfold increment
    simp only [zero_mul,add_zero]
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr (Rate.equation.mp h))
  filter_upwards [hs] with l hl
  rw [he] at hl
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hl)

namespace Varies

theorem travel (h : s.Varies x e U X) :
    ∀ᶠ l in 𝓝 (0:ℝ), Rate (X l) (s.C.onPath (X l)*U l) ∧ X l 0 = x 0+l*e := by
  filter_upwards [h.satisfy] with l hl
  have he := congrArg (fun y : V => y 0) hl
  simp only [ContinuousMap.add_apply,starts,add_zero,fixed_apply] at he
  exact ⟨Rate.equation.mpr (by rw [he]; exact hl),he⟩

theorem changes (h : s.Varies x e U X) : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt X (deriv X l) l := by
  have hh : ContDiffAt ℝ 1 X 0 := h.smooth.of_le (by simp)
  filter_upwards [hh.eventually (by simp)] with l hl
  exact (hl.differentiableAt (by simp)).hasDerivAt

theorem linearized (h : s.Varies x e U X)
    (hu : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt U (Y l) l) :
    ∀ᶠ l in 𝓝 (0:ℝ), Rate (deriv X l) (s.C.dx.onPath (X l)*deriv X l*U l +
      s.C.onPath (X l)*Y l) ∧ deriv X l 0 = e := by
  filter_upwards [eventually_eventually_nhds.mpr h.satisfy,hu,h.changes] with l hl h₁ h₂
  have h₃ : HasDerivAt (fun z => fixed (x 0+z*e)) (fixed e) l := by
    have hh := ((hasDerivAt_id' l).mul_const e).const_add (x 0)
    rw [one_mul] at hh
    exact (ContinuousLinearMap.const ℝ unitInterval : ℝ →L[ℝ] V).hasFDerivAt.comp_hasDerivAt l hh
  have h₄ := (h₃.add ((Volterra.integral (E := ℝ)).hasFDerivAt.comp_hasDerivAt l
    ((s.C.change h₂).mul h₁))).congr_of_eventuallyEq (f₁ := X) hl
  have hd := h₂.unique h₄
  have he := congrArg (fun y : V => y 0) hd
  simp only [ContinuousMap.add_apply,starts,add_zero,fixed_apply] at he
  exact ⟨Rate.equation.mpr (by rw [he]; exact hd),he⟩

end Varies
end Strip

end
end Tidal.Focus
