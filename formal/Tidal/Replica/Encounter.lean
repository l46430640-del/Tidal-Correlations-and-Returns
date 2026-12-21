import Tidal.Replica.Inference
import Tidal.Passage.Drifting

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}
open Passage Shadow Panorama
variable {z : Train} {i : ℕ} {γ : ℝ → ℝ} {δ : ℝ}

namespace Path
variable (h : Path s r z γ δ)
include h

theorem instrument : ∀ᶠ i in atTop, ∃ t,
    Peak z i t (r.line γ t) ∧
    (∀ u ∈ Icc (incoming z i) (outgoing z i),
      s.pi (r.site u (γ (r.clock u))) 0 0 = 0 ↔ u = t) ∧
    (∀ e, Gauge.Ortho e →
      Optics.electric (s.rest (r.site t (γ (r.clock t))) e) <
        Optics.magnetic (s.rest (r.site t (γ (r.clock t))) e)) ∧
    ∀ b, Reading s (r.site t (γ (r.clock t))) b → Estimate z i b := by
  have hh := (Surge.small_limit z).const_mul 4
  rw [mul_zero] at hh
  filter_upwards [bands z,interval z h.away,interval z h.causal_speed,
    interval z h.copies,hh.eventually_le_const h.margin,(scale_limit z δ).eventually
    (gt_mem_nhds one_pos)] with i hi hs hv hc hb hl
  obtain ⟨t,hp,he⟩ := hi.encounter h.margin hb hl hs hv
  have ht := hc t (Ioo_subset_Icc_self hp.location)
  refine ⟨t,hp,?_,?_,fun _ hu => ht.infer h.radial hp hu⟩
  · intro u hu
    rw [(hc _ hu).axial,← h.radial]
    exact he _ hu
  intro e ho
  have hz := hp.middle
  rw [h.radial] at hz
  exact ht.magnetic hp.away hz ho

theorem impulse : ∀ᶠ i in atTop, ∀ b, Estimate z i b →
    |measure s r z γ i - Passage.integral (parameter b)| ≤ error z i δ+60*err z i := by
  have hh := ((Surge.small_limit z).const_mul 2).div_const δ
  rw [mul_zero,zero_div] at hh
  filter_upwards [bands z,interval z h.away,interval z h.causal_speed,
    h.integral_eq,hh.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hs hv he hb b e
  rw [he]
  exact e.integrated hi h.margin hb hs hv

theorem observed {f : ℕ → ℝ} (hf : ∀ᶠ i in atTop, Estimate z i (f i)) :
    Tendsto (fun i => measure s r z γ i - Passage.integral (parameter (f i))) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := (limit z δ).add ((vanishing z).const_mul 60)
  rw [mul_zero,zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => abs_nonneg _) ((h.impulse.and hf).mono fun _ he => he.1 _ he.2)

end Path

end
end Tidal.Replica
