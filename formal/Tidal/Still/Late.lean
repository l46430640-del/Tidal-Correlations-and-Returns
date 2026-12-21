import Tidal.Still.Reserve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem late (o : Orbit) : ∀ᶠ t in atTop, width o t ≤ 1 :=
  (vanishes o).eventually_le_const zero_lt_one

theorem thinner (ht : o.a ≤ t) (hu : t ≤ u) : width o u ≤ width o t :=
  Turn.decreases hu fun _ hx => by
    have h := ht.trans hx.1
    exact ⟨_,dw h,mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (gain_nonneg h)) (positive h).le⟩

theorem area_le (ht : o.a ≤ t) (hl : width o t ≤ 1) : o.R t ≤ √(o.e t) :=
  (div_le_one (sqrt_pos.mpr (active ht))).mp hl

theorem area_wave (ht : o.a ≤ t) (hl : width o t ≤ 1) :
    o.R t*cosh (o.s t) ≤ 2*√(o.e t) := by
  have he := active ht
  have hi := pow_le_pow_left₀ (o.rpos ht).le (area_le ht hl) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,cosh_sq,sq_sqrt he.le]
  rw [sq_sqrt he.le] at hi
  have hh : (o.R t*sinh (o.s t))^2 ≤ o.e t := le_add_of_nonneg_left (sq_nonneg _)
  linarith only [hi,hh,he]

theorem squared (ht : o.a ≤ t) (hl : width o t ≤ 1) :
    o.R t*(o.R t/o.h t) ≤ spend o t := by
  have he := active ht
  have hs := sqrt_pos.mpr he
  have hh := o.hpos ht
  have hr := o.rpos ht
  unfold spend width
  field_simp
  exact (mul_le_mul_of_nonneg_right (area_le ht hl) hs.le).trans_eq (mul_self_sqrt he.le)

end
end Tidal.Still
