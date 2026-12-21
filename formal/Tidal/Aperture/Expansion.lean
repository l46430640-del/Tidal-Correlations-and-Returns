import Tidal.Aperture.HalfAngle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

/-- The number of local expansion lengths per radian. -/
def count (o : Orbit) (t θ : ℝ) :=
  Matrix.trace (Expansion.expansion (pose o t θ)) / lapse o t θ * Frame.base o t θ

theorem count_eq (ht : o.a ≤ t) (θ : ℝ) :
    count o t θ = (o.h t-o.p t*tilt (o.s t) θ/2)/o.R t := by
  rw [count,(Expansion.moments (pose_valid ht _)).1,← light]
  change (o.h t-o.p t*tilt (o.s t) θ/2)/_ * _ = _
  have := base_pos ht θ
  have := o.rpos ht
  field_simp

theorem bounds (ht : o.a ≤ t) (θ : ℝ) :
    o.h t/o.R t/2 ≤ count o t θ ∧ count o t θ ≤ 3*(o.h t/o.R t)/2 := by
  have hu := (mul_le_of_le_one_right (abs_nonneg (o.p t)) (tilt_le (o.s t) θ)).trans
    (o.p_lt ht).le
  rw [← abs_mul,abs_le] at hu
  have := o.rpos ht
  rw [count_eq ht]
  constructor <;> field_simp <;> linarith

theorem depth_id (a : Train) (i : ℕ) : exp (4*width a i)^2 = depth a i := by
  rw [sq,← exp_add,show 4*width a i+4*width a i = log (depth a i) by unfold width; ring,
    exp_log (depth_pos ..)]

/-- No metric typicality assumption enters this scale separation. -/
theorem separation (ht : t ∈ arc a i) :
    exp (4*width a i) ≤ a.o.h t / a.o.R t := by
  have he := active ht
  have h1 := a.o.rpos he
  have h2 := a.o.hpos he
  apply le_of_sq_le_sq _ (by positivity)
  rw [depth_id,div_pow]
  exact (a.o.amp_le (a.starts _) (arc_slot ht).1).trans
    (div_le_div_of_nonneg_right (a.o.e_lt he).le (sq_nonneg _))

theorem area_lower {C : ℝ} (h : Tidal.Data.Tail a.o C) (ht : t ∈ arc a i) :
    4*width a i ≤ a.o.T t := by
  apply exp_le_exp.mp
  have hp := active ht
  have hh := (separation ht).trans (div_le_div_of_nonneg_right
    (h.energy _ hp) (a.o.rpos hp).le)
  rwa [← a.o.area_eq hp,exp_neg,one_div,inv_inv] at hh

end
end Tidal.Aperture
