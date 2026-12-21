import Tidal.LocalWave.RealAxis
import Mathlib.Analysis.Calculus.ContDiff.Comp

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S U : Set ℝ} {f g h : ℝ → ℝ → E} {a x : ℝ}

def differential (v w : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

/-- A continuous time derivative and the spatial derivative at a
single point already give the joint derivative, including the first
slice of a half closed slab. -/
theorem joint (hs : Convex ℝ S) (ha : a ∈ S) {v : E}
    (ht : ∀ t ∈ S, ∀ y ∈ U, HasDerivWithinAt (fun r => f r y) (g t y) S t)
    (hc : ContinuousWithinAt (Function.uncurry g) (S ×ˢ U) (a,x))
    (hx : HasDerivAt (f a) v x) :
    HasFDerivWithinAt (Function.uncurry f) (differential (g a x) v) (S ×ˢ U) (a,x) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp hc _ he
  have hx' := hx.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hx'
  have hy : Tendsto Prod.snd (𝓝[S ×ˢ U] (a,x)) (𝓝 x) :=
    continuousAt_snd.continuousWithinAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a,x) hδ),
    self_mem_nhdsWithin,hy.eventually (hx' he)] with z hz hz' hx''
  rcases z with ⟨t,y⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
  let b := S ∩ ball a δ
  have hk : Convex ℝ b := hs.inter (convex_ball _ _)
  have hw (r : ℝ) (hr : r ∈ b) : ‖g r y - g a x‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (@h (r,y) ⟨hr.1,hz'.2⟩ (by rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hr.2) hz.2)).le
  have hv := hk.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => f r y - r • g a x) (f' := fun r => g r y - g a x)
    (fun r hr => by
      have hm := ((hasDerivAt_id' r).smul_const (g a x)).hasDerivWithinAt (s := b)
      rw [one_smul] at hm
      exact ((ht r hr.1 y hz'.2).mono inter_subset_left).sub hm)
    hw (show a ∈ b from ⟨ha,mem_ball_self hδ⟩) ⟨hz'.1,mem_ball.mpr hz.1⟩
  change ‖f a y - f a x - (y-x) • v‖ ≤ ε/2 * ‖y-x‖ at hx''
  change ‖f t y - f a x - ((t-a) • g a x + (y-x) • v)‖ ≤ ε * ‖(t,y)-(a,x)‖
  rw [show f t y - f a x - ((t-a) • g a x + (y-x) • v) =
      ((f t y - t • g a x) - (f a y - a • g a x)) + (f a y - f a x - (y-x) • v) by
    rw [sub_smul]; abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add hv hx'').trans
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  dsimp only
  nlinarith [le_max_left ‖t-a‖ ‖y-x‖,le_max_right ‖t-a‖ ‖y-x‖]

theorem regular {n : ℕ} (ho : IsOpen U)
    (ht : ∀ t ∈ Ici a, ∀ y ∈ U, HasDerivWithinAt (fun r => f r y) (g t y) (Ici a) t)
    (hx : ∀ t ∈ Ici a, ∀ y ∈ U, HasDerivAt (f t) (h t y) y)
    (hg : ContDiffOn ℝ n (Function.uncurry g) (Ici a ×ˢ U))
    (hh : ContDiffOn ℝ n (Function.uncurry h) (Ici a ×ˢ U)) :
    ContDiffOn ℝ (n+1 : ℕ) (Function.uncurry f) (Ici a ×ˢ U) := by
  have hs := (uniqueDiffOn_Ici a).prod ho.uniqueDiffOn
  rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
  refine ⟨by simp,fun z => differential (g z.1 z.2) (h z.1 z.2),?_,?_⟩
  · exact (contDiffOn_const.smulRight hg).add (contDiffOn_const.smulRight hh)
  · intro z hz
    exact joint (convex_Ici a) hz.1 ht (hg.continuousOn z hz) (hx _ hz.1 _ hz.2)

end
end Tidal.Smooth
