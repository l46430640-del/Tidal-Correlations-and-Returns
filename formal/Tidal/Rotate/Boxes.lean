import Tidal.Rotate.Normal

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! Quantitative local comparison for the entire radial family. -/

variable {M : ℝ} {d : Chart} {g : Rotation} {h z : ℝ}

theorem constants (hM : 0 ≤ M) (p : List Dir) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (d : Chart) (g : Rotation) (τ : ℝ),
      d.o.a ≤ d.t → d.o.a < τ → 2*d.H < d.o.h τ →
      ‖d.chart 0 0-g.model 0 0‖*D < 1 →
      band M ⊆ d.domain ∧ ∀ i j, ∀ t ∈ band M, ∀ r ∈ band M,
        |partials p (d.metric i j) t r - partials p (g.componentAt i j) t r| ≤
          ‖d.chart 0 0-g.model 0 0‖*D := by
  have hs : ∀ᶠ D in atTop, ∀ i j, ∀ (d : Chart) (g : Rotation) (τ : ℝ),
      d.o.a ≤ d.t → d.o.a < τ → 2*d.H < d.o.h τ →
      ‖d.chart 0 0-g.model 0 0‖*D < 1 →
      band M ⊆ d.domain ∧ ∀ t ∈ band M, ∀ r ∈ band M,
        |partials p (d.metric i j) t r - partials p (g.componentAt i j) t r| ≤
          ‖d.chart 0 0-g.model 0 0‖*D := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨C,_,hc⟩ := Rotation.estimate hM p i j
    filter_upwards [eventually_ge_atTop C] with D hD d g τ ht hτ hh h
    have he := mul_le_mul_of_nonneg_left hD (norm_nonneg (d.chart 0 0-g.model 0 0))
    obtain ⟨hu,hw⟩ := hc d g τ ht hτ hh (he.trans_lt h)
    exact ⟨hu,fun t ht r hr => (hw t ht r hr).trans he⟩
  obtain ⟨D,hD,hd⟩ := ((eventually_ge_atTop 1).and hs).exists
  refine ⟨D,hD,fun d g τ ht hτ hh h => ?_⟩
  exact ⟨(hd .O .O d g τ ht hτ hh h).1,fun i j => (hd i j d g τ ht hτ hh h).2⟩

theorem comparison (hM : 0 ≤ M) (p : List Dir) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (d : Chart) (τ h z : ℝ),
      d.o.a ≤ d.t → d.o.a < τ → 2*d.H < d.o.h τ → h^2+z^2 = 1 →
      d.gap h z * D < 1 →
      ∃ g : Rotation, Exact d g h z ∧ band M ⊆ d.domain ∧
        ∀ i j, ∀ t ∈ band M, ∀ r ∈ band M,
          |partials p (d.metric i j) t r - partials p (g.componentAt i j) t r| ≤ d.gap h z*D := by
  obtain ⟨D,hD,hd⟩ := constants hM p
  refine ⟨D,hD,fun d τ h z ht hτ hh hm he => ?_⟩
  obtain ⟨g,hg⟩ := exact_model ht hm
  have h₁ := mul_le_mul_of_nonneg_right hg.bound (zero_le_one.trans hD)
  obtain ⟨h₂,h₃⟩ := hd d g τ ht hτ hh (h₁.trans_lt he)
  exact ⟨g,hg,h₂,fun i j t ht r hr => (h₃ i j t ht r hr).trans h₁⟩

end
end Tidal.Zoom
