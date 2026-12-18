import Tidal.Counting.Order

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! A signal bracketed by two one-way levels of a continuous
auxiliary observable. Neither observable needs to be monotone. -/

structure Strip (f g : ℝ → ℝ) (l u a b : ℝ) : Prop where
  lower : Ascends f l a b
  upper : Ascends f u a b
  cont : ContinuousOn g (Icc a b)
  spread : l < u
  before : ∀ t ∈ Icc a b, f t = l → g t < 0
  after : ∀ t ∈ Icc a b, f t = u → 0 < g t
  zero : ∀ t ∈ Icc a b, f t ∈ Icc l u → g t = 0 → Up g t

namespace Strip
variable {f g : ℝ → ℝ} {l u a b s t : ℝ} (h : Strip f g l u a b)
include h

theorem ordered (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : l ≤ f s) (ht' : f t ≤ u) (v : ℝ) (hv : v ∈ Icc s t) :
    f v ∈ Icc l u := by
  have hw := Icc_subset_Icc hs.1 ht.2 hv
  constructor
  · rcases hv.1.eq_or_lt with rfl|hl
    · exact hs'
    exact (h.lower.forward hs hw hl hs').le
  rcases hv.2.eq_or_lt with rfl|hl
  · exact ht'
  exact le_of_not_ge fun hu => ht'.not_gt (h.upper.forward hw ht hl hu)

theorem unique (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : f s ∈ Icc l u) (ht' : f t ∈ Icc l u) (hgs : g s = 0) (hgt : g t = 0) : s = t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs ht' hs' hgt hgs (le_of_not_ge hst)).symm
  have hsub := Icc_subset_Icc hs.1 ht.2
  have he : Ascends g 0 s t := ⟨h.cont.mono hsub,
    fun v hv => h.zero v (hsub hv) (h.ordered hs ht hs'.1 ht'.2 v hv)⟩
  exact hst.eq_or_lt.elim id fun h' => (hgt.not_gt
    (he.forward (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) h' hgs.ge)).elim

theorem crosses (hab : a ≤ b) (ha : f a < l) (hb : u < f b) :
    ∃ t ∈ Icc a b, f t ∈ Icc l u ∧ g t = 0 := by
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc hab h.lower.cont
    (show l ∈ Icc (f a) (f b) from ⟨ha.le,(h.spread.trans hb).le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hx.2
    (h.lower.cont.mono (Icc_subset_Icc_left hx.1))
    (show u ∈ Icc (f x) (f b) from ⟨(ex.trans_lt h.spread).le,hb.le⟩)
  have ht := Icc_subset_Icc_left hx.1 hy
  have hsub := Icc_subset_Icc hx.1 ht.2
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc hy.1 (h.cont.mono hsub)
    (show (0:ℝ) ∈ Icc (g x) (g y) from ⟨(h.before _ hx ex).le,(h.after _ ht ey).le⟩)
  exact ⟨t,hsub ht',h.ordered hx ht ex.ge ey.le t ht',he⟩

end Strip

end
end Tidal.Pulse
