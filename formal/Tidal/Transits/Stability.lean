import Tidal.Transits.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage

/-- No speed or differentiability bound is needed. The observer may
even have unbounded total angular variation on the tail. -/
theorem stable (a : Train) (hx : sin x ≠ 0) (hl : Tendsto γ atTop (𝓝 x))
    (hc : ∀ᶠ t in atTop, ContinuousAt γ t) :
    Tendsto (fun i => measured a i γ-Passage.impulse a i x) atTop (𝓝 0) := by
  have hm := (offset hx).tendsto.comp hl
  have hh := continuous_sin.continuousAt.tendsto.comp hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : ContinuousAt (fun d : ℝ => (exp (2*d)-1)*3) 0 := by fun_prop
  obtain ⟨d,hd',hu⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((hd.tendsto.eventually_lt_const (show (exp (2*0)-1)*3 < ε by simpa)).filter_mono
      nhdsWithin_le_nhds)).exists
  filter_upwards [moving a hc,moving a (hh.eventually_ne hx),
    moving a (Metric.tendsto_nhds.mp hm d hd'),finite a hx,bands a]
    with i h1 h2 h3 h4 hi
  have hγ : ContinuousOn γ (zone a i) := fun _ ht => (h1 _ ht).continuousWithinAt
  rw [Real.dist_eq,sub_zero]
  refine (relative hi hx hγ (d := d) fun t ht =>
    ⟨h2 _ ht,(Real.dist_eq .. ▸ h3 _ ht : |Taub.offset (γ t)-Taub.offset x| < d).le⟩).trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4
    (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))) hu

theorem integrated (a : Train) (hx : sin x ≠ 0) (hl : Tendsto γ atTop (𝓝 x))
    (hc : ∀ᶠ t in atTop, ContinuousAt γ t) :
    Tendsto (fun i => measured a i γ-integral (Q a i)) atTop (𝓝 0) := by
  have hh := (stable a hx hl hc).add (normal a hx)
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_sub_cancel ..

end
end Tidal.Transits
