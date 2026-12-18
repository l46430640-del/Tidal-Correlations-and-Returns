import Tidal.Precision.Exponent

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

open Flux

structure Cost {ι : Type} (l : Filter ι) (T : ι → ℝ) (W : ι → Mat) : Prop where
  small : Accurate l T (fun i => radius (W i) + 1)
  gain : Accurate l T (fun i => 1/Gstar (W i) + 1)
  law : Accurate l T (fun i => radius (W i) / tolerance (W i))
  budget : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, 0 < radius (W i) ∧ 1 < Gstar (W i) ∧
    |log (radius (W i)) + 2*log (Gstar (W i))| ≤ ε*log (Gstar (W i))

variable {ι : Type} {l : Filter ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t : ι → ℝ} {j : ι → ℕ} {W : ι → Mat} {T : ι → ℝ}

theorem cost (r : Series b p C δ l j t) (w : Traveller b.o a p C) :
    Cost l (fun i => b.o.T (t i)) (fun i => imageAt b a p (t i)) := by
  constructor
  · apply accurate (forward r.late) r.wide
    intro s hu g
    obtain ⟨_,h⟩ := crossing w g (r.event.filter_mono hu)
    simp only [add_sub_cancel_right]; exact h.small
  · apply accurate (forward r.late) r.wide
    intro s hu g
    obtain ⟨_,h⟩ := crossing w g (r.event.filter_mono hu)
    simp only [add_sub_cancel_right]; exact h.inverse
  · apply accurate (forward r.late) r.wide
    intro s hu g
    obtain ⟨_,h⟩ := crossing w g (r.event.filter_mono hu)
    exact h.measured
  intro ε hε
  apply ultra
  intro u hu
  have g := visit ((forward r.late).mono_left hu) (r.wide.filter_mono hu)
  obtain ⟨_,h⟩ := crossing w g (r.event.filter_mono hu)
  exact h.budget _ hε

namespace Cost
variable (g : Cost l T W)
include g

theorem threshold (hT : Tendsto T l atTop) :
    Tendsto (fun i => radius (W i)) l (𝓝 0) := by
  simpa using (g.small.tends hT).sub_const 1

theorem boosted (hT : Tendsto T l atTop) :
    Tendsto (fun i => Gstar (W i)) l atTop := by
  have hi : Tendsto (fun i => 1/Gstar (W i)) l (𝓝 0) := by
    simpa using (g.gain.tends hT).sub_const 1
  apply tendsto_atTop.2
  intro B
  filter_upwards [g.budget 1 one_pos,hi.eventually (gt_mem_nhds
    (one_div_pos.mpr (show 0 < |B|+1 by positivity)))] with i hp hh
  exact (le_abs_self B).trans ((lt_add_one _).trans
    ((one_div_lt_one_div (zero_lt_one.trans hp.2.1) (by positivity)).mp hh)).le

theorem exponent :
    Tendsto (fun i => log (radius (W i)) / log (Gstar (W i))) l (𝓝 (-2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [g.budget _ (half_pos hε)] with i hi
  have hg := log_pos hi.2.1
  rw [Real.dist_eq,sub_neg_eq_add,div_add' _ _ _ hg.ne',abs_div,abs_of_pos hg,
    div_lt_iff₀ hg]
  exact hi.2.2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hg)

end Cost

end
end Tidal.Precision
