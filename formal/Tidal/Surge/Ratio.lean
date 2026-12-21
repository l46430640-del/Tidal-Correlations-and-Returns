import Tidal.Pulse.Arc

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}

/-- Contrast between H and twice the density in twist units. It
does not require solving the quadratic for either of its roots. -/
def contrast (o : Orbit) (t : ℝ) := (o.h t-2*o.n t)/√(o.φ t)

theorem positive (ht : o.a ≤ t) : 0 < o.e t :=
  (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)

theorem drops (ht : o.a ≤ t) (hu : t ≤ u) : o.e u ≤ o.e t :=
  decreases hu fun z hz => ⟨_,o.de (ht.trans hz.1),
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (o.npos (ht.trans hz.1)).le)
      (sq_nonneg _)⟩

theorem contrast_rate (ht : o.a ≤ t) :
    HasDerivAt (contrast o) ((o.h t^2-o.e t-o.j t^2/2)/√(o.φ t)) t := by
  have hp := sqrt_pos.mpr (o.φpos ht)
  apply (((o.dh ht).sub ((o.flow _ ht).hn.const_mul 2)).div (Frame.twist_deriv ht) hp.ne').congr_deriv
  simp only [Pi.sub_apply]
  field_simp
  linear_combination -2*o.constraint ht

theorem contrast_bound (ht : o.a ≤ t) (he : 2*o.e t ≤ o.h t^2) :
    o.n t/4 ≤ (o.h t^2-o.e t-o.j t^2/2)/√(o.φ t) := by
  have hn := o.npos ht
  have hh := o.hpos ht
  have hs : √(o.φ t) ≤ o.h t := by
    apply (sqrt_le_iff ..).mpr
    refine ⟨hh.le,?_⟩
    linarith only [sq_nonneg (o.h t-2*o.n t),o.constraint ht,positive ht]
  rw [le_div_iff₀ (sqrt_pos.mpr (o.φpos ht))]
  have hj : o.j t^2 ≤ o.e t := le_add_of_nonneg_left (sq_nonneg _)
  linarith only [mul_le_mul (o.n_lt ht).le hs (sqrt_nonneg _) hh.le,he,hj]

theorem low_density (ht : o.a ≤ t) (he : 2*o.e t ≤ o.h t^2)
    (hc : 1 ≤ contrast o t) : 4*o.n t ≤ o.h t := by
  rw [contrast,le_div_iff₀ (sqrt_pos.mpr (o.φpos ht)),one_mul] at hc
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) hc 2
  rw [sq_sqrt (o.φpos ht).le] at hs
  have hm : (o.h t/2)^2 ≤ (o.h t-2*o.n t)^2 := by linarith only [hs,o.constraint ht,he]
  linarith only [le_of_sq_le_sq hm ((sqrt_nonneg _).trans hc)]

theorem thin (h : ∀ᶠ t in atTop, 2*o.e t ≤ o.h t^2) :
    ∀ᶠ t in atTop, 4*o.n t ≤ o.h t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and h)
  filter_upwards [eventually_ge_atTop b,
    o.T_atTop.eventually (eventually_ge_atTop (o.T b+4-4*contrast o b))] with t ht hT
  apply low_density (hb t ht).1 (hb t ht).2
  have hc := deriv_compare (f := fun u => o.T u/4) (g := contrast o) ht fun v hv => by
    obtain ⟨ha,he⟩ := hb v hv.1
    exact ⟨_,_,(o.dT ha).div_const 4,contrast_rate ha,contrast_bound ha he⟩
  linarith only [hT,hc]

end
end Tidal.Surge
