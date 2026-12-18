import Tidal.Echo.Resolution

open Set Filter Topology Real MeasureTheory
namespace Tidal.Echo

/-- Arbitrarily close distinct pairs on a positive-measure thick set. -/
theorem fine_neBot {E : Set ℝ} (hv : 0 < volume E) (ht : Thick E) :
    NeBot (fine E) := by
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hv.ne'
  apply comap_neBot_iff.mpr
  intro t h
  obtain ⟨B,hB⟩ := mem_atTop_sets.mp h
  obtain ⟨a,ha,hx'⟩ := exists_rat_btwn (sub_lt_self x (exp_pos (-B)))
  obtain ⟨b,hx'',hb⟩ := exists_rat_btwn (lt_add_of_pos_right x (exp_pos (-B)))
  have hp := ht x hx a b ⟨hx',hx''⟩
  have hne : ¬ (Ioo (a:ℝ) (b:ℝ) ∩ E ⊆ {x}) :=
    fun hs => hp.ne' (measure_mono_null hs (measure_singleton x))
  obtain ⟨y,⟨⟨hl,hr⟩,hy⟩,hn⟩ := Set.not_subset.mp hne
  refine ⟨(⟨y,hy⟩,⟨x,hx⟩),hB _ ?_⟩
  change B ≤ -log |y-x|
  rw [le_neg,log_le_iff_le_exp (abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from hn))),abs_le]
  constructor <;> linarith

end Tidal.Echo
