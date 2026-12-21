import Tidal.Paths.Passenger

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

theorem duration (ht : Timelike γ s a) (hg : ∀ t ≥ a, γ.rate s t = g t)
    (hf : ∀ t ≥ a, HasDerivAt f (-g t) t) (hb : a ≤ b) :
    γ.length s a b = f a - f b := by
  have hi : ∀ t ∈ uIcc a b, HasDerivAt (-f) (γ.rate s t) t := by
    rw [uIcc_of_le hb]
    intro t hh
    exact (hf _ hh.1).neg.congr_deriv ((neg_neg _).trans (hg _ hh.1).symm)
  rw [Route.length,intervalIntegral.integral_eq_sub_of_hasDerivAt hi (ht.past b hb).integrable]
  simp [sub_eq_add_neg,add_comm]

theorem Timelike.remaining (h : Timelike γ s a) (hT : γ.T = id)
    (hg : ∀ t ≥ a, γ.rate s t = g t)
    (hf : ∀ t ≥ a, HasDerivAt f (-g t) t) (hl : Tendsto f atTop (𝓝 0)) :
    γ.remaining s a =ᶠ[atTop] f := by
  have ht : Tendsto (γ.length s a) atTop (𝓝 (f a)) := by
    simpa only [sub_zero] using (hl.const_sub (f a)).congr'
      ((eventually_ge_atTop a).mono fun _ ha => (duration h hg hf ha).symm)
  filter_upwards [eventually_ge_atTop a] with t ha
  have he : γ.mark a t = t := by
    have hv := (h.toRuns.reaches (show γ.T a ≤ t by rwa [hT])).2
    rwa [hT] at hv
  rw [Route.remaining,ht.limUnder_eq,he,duration h hg hf ha,sub_sub_cancel]

theorem realize {x : ℝ} (s : Model)
    (hg : ∀ᶠ t in atTop, ContinuousAt g t ∧ 0 < g t ∧ g t ≤ 1 ∧
      HasDerivAt f (-(s.N (t,x)*g t)) t) (hl : Tendsto f atTop (𝓝 0)) :
    ∃ a γ, Timelike γ s a ∧ γ.T = id ∧ γ.x = (fun _ => x) ∧ γ.remaining s a =ᶠ[atTop] f := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hg
  let v := fun t : ℝ => g (max a t)
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (ha _ (le_max_left a t)).1.comp (continuous_const.max continuous_id).continuousAt
  obtain ⟨h,he⟩ := rides (a := a) s x hv fun t _ =>
    ⟨(ha _ (le_max_left a t)).2.1,(ha _ (le_max_left a t)).2.2.1⟩
  refine ⟨a,_,h,rfl,rfl,h.remaining rfl he ?_ hl⟩
  intro t ht
  dsimp only [v]
  rw [max_eq_right ht]
  exact (ha _ ht).2.2.2

end
end Tidal.Paths
