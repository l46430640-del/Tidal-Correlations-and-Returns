import Tidal.Vacuum.Observer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

variable {T θ : ℝ → ℝ} {a b β r : ℝ}

private theorem compose {f g : ℝ → ℝ} {K : NNReal}
    (hg : LipschitzOnWith K g (f '' uIcc a b)) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hp : 0 < (K:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,hh⟩ := hf (ε / (K+1)) (by positivity)
  refine ⟨δ,hδ,fun E he h => ?_⟩
  apply lt_of_le_of_lt _ ((lt_div_iff₀' hp).mp (hh E he h))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hv := he.1 i hi
  exact (hg.dist_le_mul _ (mem_image_of_mem _ hv.1) _ (mem_image_of_mem _ hv.2)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private theorem smooth {f g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  obtain ⟨K,hK⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
  exact compose hK hf

private theorem increasing {f : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc a b → 0 ≤ deriv f x) : f a ≤ f b := by
  rw [← sub_nonneg,← h.integral_deriv_eq_sub]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hab (ae_restrict_iff' measurableSet_Icc |>.mpr hd)

theorem forward (h : AbsolutelyContinuousOnInterval T a b) (hab : a ≤ b)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc a b → 0 ≤ deriv T x) : MonotoneOn T (Icc a b) := by
  intro x hx y hy hxy
  have hi := Icc_subset_Icc hx.1 hy.2
  apply increasing (h.mono (by rwa [uIcc_of_le hab,uIcc_of_le hxy])) hxy
  exact hd.mono fun _ hd ht => hd (hi ht)

/-- Clipping the angular margin replaces a first-exit argument. At
the corner the derivative, if it exists, vanishes at a minimum. -/
theorem barrier (hab : a ≤ b) (hT : AbsolutelyContinuousOnInterval T a b)
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hβ : |β| = 1)
    (ha : 3*r+reach (T a) < β*sin (θ a))
    (h : ∀ᵐ t : ℝ, t ∈ Icc a b → 3*r+reach (T t) < β*sin (θ t) →
      |deriv θ t| ≤ exp (-(T t/2))*deriv T t) :
    3*r+reach (T b) < β*sin (θ b) := by
  let d := fun t => β*sin (θ t) - reach (T t)
  let q := fun t => max (d t) (3*r)
  have hd : AbsolutelyContinuousOnInterval d a b := by
    exact (smooth (g := fun y => β*sin y) (by fun_prop) hθ).sub
      (smooth (g := reach) (by unfold reach; fun_prop) hT)
  have hq : AbsolutelyContinuousOnInterval q a b :=
    compose (g := fun x => max x (3*r)) (f := d)
      (LipschitzWith.id.max_const (3*r)).lipschitzOnWith hd
  have hg : q a ≤ q b := by
    apply increasing hq hab
    filter_upwards [h,hθ.ae_differentiableAt,hT.ae_differentiableAt] with t ht hv hu h'
    by_cases hw : 3*r < d t
    · have h'' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
      have hx := (hv h'').hasDerivAt
      have hy := (hu h'').hasDerivAt
      have hz : HasDerivAt d (β*(cos (θ t)*deriv θ t)+exp (-(T t/2))*deriv T t) t := by
        convert! (hx.sin.const_mul β).sub (((hy.div_const 2).neg.exp).const_mul 2) using 1
        simp only [Pi.neg_apply]
        ring
      have he : q =ᶠ[𝓝 t] d := (hz.continuousAt.eventually (lt_mem_nhds hw)).mono
        fun y hh => max_eq_left hh.le
      rw [he.deriv_eq,hz.deriv]
      have hle := ht h' (by unfold d at hw; linarith)
      have hs : |β*(cos (θ t)*deriv θ t)| ≤ |deriv θ t| := by
        rw [abs_mul,hβ,one_mul,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      linarith only [hle,(abs_le.mp hs).1]
    have hs : IsLocalMin q t := .of_forall fun y => by
      simp only [q,max_eq_right (le_of_not_gt hw)]
      exact le_max_right _ _
    exact hs.deriv_eq_zero.ge
  have hp : 3*r < d a := by unfold d; linarith
  have hz : 3*r < q b := hp.trans_le ((le_max_left _ _).trans hg)
  simpa only [q,d,lt_max_iff,lt_self_iff_false,or_false,lt_sub_iff_add_lt] using hz

theorem compare {G v : ℝ → ℝ} (hg : ∀ x, HasDerivAt G (v x) x)
    (hs : ContDiff ℝ 1 G) (hab : a ≤ b)
    (hT : AbsolutelyContinuousOnInterval T a b) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (h : ∀ᵐ t : ℝ, t ∈ Icc a b → |deriv θ t| ≤ v (T t)*deriv T t) :
    |θ b-θ a| ≤ G (T b)-G (T a) := by
  have hc := smooth hs hT
  have hu : ∀ᵐ t : ℝ, t ∈ Icc a b →
      0 ≤ deriv ((G ∘ T)-θ) t ∧ 0 ≤ deriv ((G ∘ T)+θ) t := by
    filter_upwards [h,hθ.ae_differentiableAt,hT.ae_differentiableAt] with t ht hv hw ht'
    have hm : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hx := (hv hm).hasDerivAt
    have hy := (hg _).comp t (hw hm).hasDerivAt
    rw [(hy.sub hx).deriv,(hy.add hx).deriv]
    constructor <;> linarith only [abs_le.mp (ht ht')]
  have h₁ := increasing (hc.sub hθ) hab (hu.mono fun t h h' => (h h').1)
  have h₂ := increasing (hc.add hθ) hab (hu.mono fun t h h' => (h h').2)
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

end
end Tidal.Causal
