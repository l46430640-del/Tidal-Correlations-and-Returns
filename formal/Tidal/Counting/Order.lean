import Tidal.Pulse.Uniform

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! A continuously observed signal whose speed is positive each
time it takes a given value takes that value at most once. -/

def Up (f : ℝ → ℝ) (t : ℝ) := ∃ d > 0, HasDerivAt f d t

variable {f : ℝ → ℝ} {a b l s t : ℝ}

theorem Up.right (h : Up f t) : ∀ᶠ u in 𝓝[>] t, f t < f u := by
  obtain ⟨_,hd,hf⟩ := h
  filter_upwards [(hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually (lt_mem_nhds hd),
    self_mem_nhdsWithin] with u hu ht
  rw [slope_def_field] at hu
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (show t < u from ht))).mp hu)

theorem Up.left (h : Up f t) : ∀ᶠ u in 𝓝[<] t, f u < f t := by
  obtain ⟨_,hd,hf⟩ := h
  filter_upwards [(hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually (lt_mem_nhds hd),
    self_mem_nhdsWithin] with u hu ht
  rw [slope_def_field] at hu
  exact sub_neg.mp ((div_pos_iff.mp hu).resolve_left
    (fun e => (sub_neg.mpr (show u < t from ht)).not_ge e.2.le)).1

structure Ascends (f : ℝ → ℝ) (l a b : ℝ) : Prop where
  cont : ContinuousOn f (Icc a b)
  up : ∀ t ∈ Icc a b, f t = l → Up f t

namespace Ascends
variable (h : Ascends f l a b)
include h

theorem forward (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t) (hl : l ≤ f s) :
    l < f t := by
  have hr : ∀ᶠ u in 𝓝[>] s, l < f u := by
    rcases hl.eq_or_lt with he|he
    · rw [he]; exact (h.up _ hs he.symm).right
    exact ((h.cont.continuousWithinAt hs).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hs.1,hst.trans_le ht.2⟩)).eventually (lt_mem_nhds he)
  have hh : ∀ᶠ u in 𝓝[>] s, s < u ∧ u < t ∧ l < f u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hst),hr]
      with _ h1 h2 h3 using ⟨h1,h2,h3⟩
  obtain ⟨x,hx,hx',hfx⟩ := hh.exists
  by_contra! hb
  have hsub : Icc x t ⊆ Icc a b := Icc_subset_Icc (hs.1.trans hx.le) ht.2
  have hc := h.cont.mono hsub
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := l))
  have hroot := intermediate_value_Icc' hx'.le hc (show l ∈ Icc (f t) (f x) from ⟨hb,hfx.le⟩)
  obtain ⟨r,⟨hr,hr'⟩,hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
    (show (Icc x t ∩ f ⁻¹' {l}).Nonempty from by
      obtain ⟨r,hr,hf⟩ := hroot; exact ⟨r,hr,hf⟩)
  change f r = l at hr'
  have hxr := hr.1.lt_of_ne (fun e => hfx.ne (by rw [e,hr']))
  have hlt : ∀ᶠ y in 𝓝[<] r, x < y ∧ y < r ∧ f y < f r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxr),self_mem_nhdsWithin,
      (h.up _ (hsub hr) hr').left] with _ h1 h2 h3 using ⟨h1,h2,h3⟩
  obtain ⟨y,hy,hy',hfy⟩ := hlt.exists
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' (show x ≤ y from hy.le)
    (hc.mono (Icc_subset_Icc_right ((show y < r from hy').le.trans hr.2)))
    (show l ∈ Icc (f y) (f x) from ⟨hfy.le.trans hr'.le,hfx.le⟩)
  exact (hv.2.trans_lt (show y < r from hy')).not_ge
    (hmin ⟨⟨hv.1,hv.2.trans ((show y < r from hy').le.trans hr.2)⟩,hv'⟩)
end Ascends

end
end Tidal.Pulse
