import Tidal.Strip.Control
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {u v : α → X → ℂ}

theorem log_real {z : ℂ} (hp : 0 < z.re) (h : z.im = 0) : (Complex.log z).im = 0 :=
  (Complex.log_im z).trans <| Complex.arg_eq_zero_iff.mpr ⟨hp.le,h⟩

theorem Regular.log (hf : Regular B R f) (hp : ∀ᶠ z in (B.space X).l, 0 < (f z.1 z.2).re) :
    Regular B R (fun z x => Complex.log (f z x)) := by
  filter_upwards [hf,hp] with z hz he
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl he)
  exact ⟨hz.joint.clog hs,
    hz.diff.clog hs,fun h => log_real he (hz.real h)⟩

theorem Datum.positive (h : Datum s R u) (hu : Away s (fun i => u i 0))
    (hp : ∀ᶠ i in s.l, 0 < (u i 0).re) :
    ∀ᶠ z in (s.space X).l, 0 < (u z.1 z.2).re := by
  obtain ⟨k,hk⟩ := hu
  filter_upwards [Scale.lift X hp,Scale.lift X hk,Scale.lift X (Scale.zero_mem h.real),
    h.tame.variation (k-1),Scale.lift X (s.enlarge k 2)] with z h₁ h₂ h₃ hv he
  have hm : ‖u z.1 0‖ = (u z.1 0).re := by
    rw [← Complex.re_add_im (u z.1 0),h₃ R.zero_mem]
    simp [Real.norm_of_nonneg h₁.le]
  have hn := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re] at hn
  linarith [(abs_le.mp hn).1,s.pos (k-1) z.1]

theorem norm_log_le (z : ℂ) (hz : z ≠ 0) :
    ‖Complex.log z‖ ≤ ‖z‖ + ‖z⁻¹‖ + Real.pi := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.log_im]
  apply add_le_add _ (Complex.abs_arg_le_pi z)
  rw [Complex.log_re,abs_le,norm_inv]
  have hp := norm_pos_iff.mpr hz
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  constructor <;> linarith [inv_pos.mpr hp]

theorem Datum.log (h : Datum s R u) (hu : Away s (fun i => u i 0))
    (hp : ∀ᶠ i in s.l, 0 < (u i 0).re) : Datum s R (fun i x => Complex.log (u i x)) := by
  have he := h.positive hu hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · filter_upwards [h.tame.diff,he] with z hd hz
    exact hd.clog (Complex.mem_slitPlane_iff.mpr (.inl hz))
  · obtain ⟨k,hk⟩ := h.tame.size.pair (h.tame.inv hu).size
    refine ⟨max k 1 + 1,?_⟩
    filter_upwards [hk,(h.tame.apart hu).ne,(s.space X).nonneg,
      (s.space X).absorb 3 (max k 1),((s.space X).grows zero_lt_one).eventually
        (eventually_ge_atTop Real.pi)] with z hz hn h₀ ha hπ
    have hk' := Scale.mono h₀ (le_max_left k 1)
    have hπ' := hπ.trans (Scale.mono h₀ (le_max_right k 1))
    refine (norm_log_le _ hn).trans ?_
    linarith [hz.1,hz.2]
  · filter_upwards [h.real,he] with z hr h' hx
    exact log_real h' (hr hx)

end
end Tidal.Strip
