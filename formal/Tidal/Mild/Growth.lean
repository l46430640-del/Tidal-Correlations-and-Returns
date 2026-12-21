import Tidal.Mild.Virial
import Tidal.Mild.Square

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u x L s κ : ℝ}

theorem nonnegative (ht : o.a ≤ t) (h : Large (span o t)) :
    0 ≤ production (span o t) (o.s t) (o.p t) (o.h t)
      (o.n t) (o.φ t) (o.e t) (o.j t) (o.s t*o.R t^2*sinh (o.s t)*cosh (o.s t)) := by
  have hs := width ht h.pos.le
  have hk := h.kinetic (p := o.p t) (o.φpos ht).le (o.npos ht).le (o.constraint ht)
    (wave_pos ht) (show o.j t^2 ≤ o.e t by exact le_add_of_nonneg_left (sq_nonneg _)) hs
  have hb : B (span o t)+2 ≤ slope (span o t) := by unfold B slope; linarith only [h.high]
  have hu := mul_nonneg (o.φpos ht).le (sub_nonneg.mpr (h.reserve hs).1)
  have hE : o.e t = o.p t^2+o.j t^2 := rfl
  unfold production
  linarith only [potential ht h,hk,hu,hE,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (o.p t)),
    mul_le_mul_of_nonneg_right h.long (sq_nonneg (o.j t)),sq_nonneg (o.p t)]

theorem virial_bounds (ht : o.a ≤ t) (h : Large (span o t)) :
    o.h t*span o t^2/4 ≤ virial o t ∧ virial o t ≤ 3*(o.h t*span o t^2) := by
  obtain ⟨hs,_,hb⟩ := h.reserve (width ht h.pos.le)
  have hp : |B (span o t)*o.s t*o.p t| ≤ span o t^2*o.h t := by
    rw [abs_mul]
    exact mul_le_mul hb (o.p_lt ht).le (abs_nonneg _) (sq_nonneg _)
  have hn := o.npos ht
  have hh := o.hpos ht
  unfold virial
  constructor
  · linarith only [(abs_le.mp hp).2,mul_le_mul_of_nonneg_right h.bounds.1 hh.le,
      mul_le_mul_of_nonneg_right (o.n_lt ht).le (sq_nonneg (span o t)),
      mul_nonneg hn.le (mul_nonneg h.dpos (sq_nonneg (o.s t)))]
  linarith only [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right h.bounds.2 hh.le,
    mul_nonneg hn.le (sub_nonneg.mpr hs)]

theorem compare (hu : o.a ≤ u) (ht : u ≤ t) (h : ∀ x ≥ u, Large (span o x)) :
    o.h u/12 ≤ o.h t*span o t^2 := by
  have hm : MonotoneOn (virial o) (Icc u t) := by
    apply Turn.increasing
    intro x hx
    have ha := hu.trans hx.1
    exact ⟨_,derivative ha (h x hx.1).pos,nonnegative ha (h x hx.1)⟩
  have hw := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hh := virial_bounds hu (h u le_rfl)
  linarith only [hw,hh.1,(virial_bounds (hu.trans ht) (h t ht)).2,
    le_mul_of_one_le_right (o.hpos hu).le (one_le_pow₀ (h u le_rfl).one (n := 2))]

theorem growth (o : Orbit) : ∃ c > 0, ∀ᶠ t in atTop, c ≤ o.h t*span o t^2 := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (late o)
  have ha := (hu u le_rfl).1
  exact ⟨_,div_pos (o.hpos ha) (by norm_num : (0:ℝ) < 12),
    (eventually_ge_atTop u).mono fun _ ht => compare ha ht (fun x hx => (hu x hx).2)⟩

end
end Tidal.Mild
