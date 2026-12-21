import Tidal.Kinetic.Multiplier

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {σ : ℝ}

def side (o : Orbit) (t : ℝ) := if 0 ≤ o.s t then (1:ℝ) else -1
def speed (o : Orbit) (t : ℝ) := √(o.e t)
def cosine (o : Orbit) (t : ℝ) := side o t*o.p t/speed o t
def virial (q : ℝ) (o : Orbit) (t : ℝ) :=
  o.n t*|o.s t| *speed o t*clipped q (cosine o t)

theorem positive (ht : o.a ≤ t) : 0 < o.e t :=
  (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)

theorem speed_pos (ht : o.a ≤ t) : 0 < speed o t := sqrt_pos.mpr (positive ht)
theorem square (ht : o.a ≤ t) : speed o t^2 = o.e t := sq_sqrt (positive ht).le

theorem sign_sq (o : Orbit) (t : ℝ) : side o t^2 = 1 := by unfold side; split <;> norm_num

theorem sign_abs (o : Orbit) (t : ℝ) : side o t*o.s t = |o.s t| := by
  unfold side
  split
  · rw [one_mul,abs_of_nonneg ‹0 ≤ o.s t›]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹¬0 ≤ o.s t›)]

theorem cosine_sq (ht : o.a ≤ t) : cosine o t^2 * o.e t = o.p t^2 := by
  rw [cosine,div_pow,mul_pow,sign_sq,one_mul,square ht,div_mul_cancel₀ _ (positive ht).ne']

theorem below (ht : o.a ≤ t) (hs : o.s t ≠ 0) : cosine o t < 1 := by
  have hp : 0 < o.j t^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (o.rpos ht).ne' (mt sinh_eq_zero.mp hs))
  have hl : cosine o t^2 < 1 := by
    apply lt_of_mul_lt_mul_right _ (positive ht).le
    rw [cosine_sq ht,one_mul]
    exact lt_add_of_pos_right _ hp
  nlinarith only [hl,sq_nonneg (cosine o t-1)]

theorem near (ht : o.a ≤ t) (hs : o.s t ≠ 0) :
    ∀ᶠ u in 𝓝 t, side o u = side o t := by
  have hc := (o.flow _ ht).hs.continuousAt
  rcases lt_or_gt_of_ne hs with hl|hl
  · filter_upwards [hc.eventually (gt_mem_nhds hl)] with u hu
    rw [side,side,if_neg hl.not_ge,if_neg (show o.s u < 0 from hu).not_ge]
  · filter_upwards [hc.eventually (lt_mem_nhds hl)] with u hu
    rw [side,side,if_pos hl.le,if_pos (show 0 < o.s u from hu).le]

theorem Critical.nonneg (h : Critical q) (ht : o.a ≤ t) : 0 ≤ virial q o t := by
  have hn := o.npos ht
  have hv := speed_pos ht
  exact mul_nonneg (by positivity) (h.clip _).1

theorem Critical.continuous (h : Critical q) (ht : o.a ≤ t) :
    ContinuousAt (virial q o) t := by
  have hd := o.flow _ ht
  have hV : ContinuousAt (speed o) t := (o.de ht).continuousAt.sqrt
  have hf := (hd.hn.continuousAt.mul hd.hs.continuousAt.abs).mul hV
  by_cases hs : o.s t = 0
  · have hl : Tendsto (fun u => o.n u*|o.s u| *speed o u) (𝓝 t) (𝓝 0) := by
      simpa only [Pi.mul_apply,hs,abs_zero,mul_zero,zero_mul] using! hf.tendsto
    rw [ContinuousAt,show virial q o t = 0 by simp [virial,hs]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_ <;>
      filter_upwards [hd.hn.continuousAt.eventually (lt_mem_nhds hd.lapse)] with u hu
    · exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hu) (abs_nonneg _))
        (sqrt_nonneg _)) (h.clip _).1
    · exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (le_of_lt hu) (abs_nonneg _))
        (sqrt_nonneg _)) (h.clip _).2
  have hc : ContinuousAt (side o) t :=
    continuousAt_const.congr ((near ht hs).mono fun _ h' => h'.symm)
  exact hf.mul ((h.cont (below ht hs)).comp
    ((hc.mul hd.hp.continuousAt).div hV (speed_pos ht).ne'))

end
end Tidal.Kinetic
