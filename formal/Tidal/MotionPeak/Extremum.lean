import Tidal.MotionPeak.Derivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {w : ℝ → ℝ}

theorem stationary (ht : o.a ≤ t) (hγ : HasDerivAt γ (o.R t*w t) t)
    (h : IsLocalMax (length o γ) t) : reading o γ w t = 0 := by
  have he := h.hasDerivAt_eq_zero (first ht hγ)
  have hu : 0 < length o γ t := U_pos ..
  simpa [div_eq_zero_iff,hu.ne'] using he

/-- A one-sided test suffices even at a turning point shared by
successive sweeps. -/
theorem necessary (ht : o.a ≤ t) (hγ : ∀ x, t ≤ x → HasDerivAt γ (o.R x*w x) x)
    (hw : HasDerivAt w d t) (h : IsLocalMax (length o γ) t) :
    0 ≤ slope (pose o t (γ t)) (w t) d := by
  have hh := stationary ht (hγ t le_rfl) h
  by_contra! hn
  have he : Up (fun x => -reading o γ w x) t :=
    ⟨_,neg_pos.mpr hn,(second ht (hγ t le_rfl) hw).neg⟩
  have hs : ∀ᶠ x in 𝓝[>] t, reading o γ w x < 0 := by
    filter_upwards [he.right] with x hx
    exact (neg_lt_neg_iff.mp hx).trans_eq hh
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨x,hx,hl,hu⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
    (Ioo_mem_nhdsGT hr)).exists
  let f := length o γ
  let g := fun x => -reading o γ w x*f x/2
  have hg (y) (hy : y ∈ Icc t x) : HasDerivAt f (g y) y :=
    first (ht.trans hy.1) (hγ _ hy.1)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f g hl
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => hg y (Ioo_subset_Icc_self hy))
  have hp : 0 < g y := div_pos (mul_pos (neg_pos.mpr (hsub
    (show y ∈ Ioo t r from ⟨hy.1,hy.2.trans hu⟩))) (U_pos ..)) two_pos
  rw [hy'] at hp
  exact (not_lt.mpr hx) (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hl)).mp hp))

end
end Tidal.MotionPeak
