import Tidal.Frame.Circular

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! The physical polarization pair and its transport along arbitrary
curves. The denominator never vanishes, including on the axes. -/

def cone (s θ : ℝ) := cosh s - cos θ*sinh s
def tilt (s θ : ℝ) := (sinh s - cos θ*cosh s)/cone s θ
def spin (s θ : ℝ) := sin θ/cone s θ

theorem cone_pos (s θ : ℝ) : 0 < cone s θ := by
  have hh : |sinh s| < cosh s := by
    rw [abs_lt]
    constructor <;> linarith [cosh_sub_sinh s,cosh_add_sinh s,exp_pos s,exp_pos (-s)]
  have he : cos θ*sinh s ≤ |sinh s| := (le_abs_self (cos θ*sinh s)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ))
  exact sub_pos.mpr (he.trans_lt hh)

theorem cone_upper (s θ : ℝ) : cone s θ ≤ 2*cosh s := by
  have := cone_pos s (θ+π)
  rw [cone,cos_add_pi] at this
  unfold cone
  linarith

theorem cone_inverse (s θ : ℝ) : 1/cone s θ = cosh s-tilt s θ*sinh s := by
  have := cone_pos s θ
  rw [tilt]
  field_simp
  unfold cone
  linarith only [cosh_sq_sub_sinh_sq s]

theorem angle_unit (s θ : ℝ) : tilt s θ ^ 2 + spin s θ ^ 2 = 1 := by
  have := cone_pos s θ
  unfold tilt spin
  field_simp
  unfold cone
  linear_combination sin_sq_add_cos_sq θ + (cos θ^2-1)*cosh_sq_sub_sinh_sq s

theorem tilt_le (s θ : ℝ) : |tilt s θ| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [angle_unit s θ,sq_nonneg (spin s θ)]

theorem spin_le (s θ : ℝ) : |spin s θ| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [angle_unit s θ,sq_nonneg (tilt s θ)]

variable {s θ : ℝ → ℝ} {t p w : ℝ}

theorem dcone (hs : HasDerivAt s p t) (hθ : HasDerivAt θ w t) :
    HasDerivAt (fun u => cone (s u) (θ u))
      (p*(sinh (s t)-cos (θ t)*cosh (s t))+w*sin (θ t)*sinh (s t)) t := by
  convert hs.cosh.sub (hθ.cos.mul hs.sinh) using 1
  all_goals first | rfl | ring

theorem dtilt (hs : HasDerivAt s p t) (hθ : HasDerivAt θ w t) :
    HasDerivAt (fun u => tilt (s u) (θ u))
      (p*spin (s t) (θ t)^2 + w*spin (s t) (θ t)/cone (s t) (θ t)) t := by
  have hp := cone_pos (s t) (θ t)
  convert (hs.sinh.sub (hθ.cos.mul hs.cosh)).div (dcone hs hθ) hp.ne' using 1
  all_goals first | rfl | skip
  simp only [Pi.sub_apply,Pi.mul_apply,spin]
  field_simp
  unfold cone
  linear_combination p*sin_sq_add_cos_sq (θ t) +
    (p*(cos (θ t)^2-1)-w*sin (θ t))*cosh_sq_sub_sinh_sq (s t)

theorem dspin (hs : HasDerivAt s p t) (hθ : HasDerivAt θ w t) :
    HasDerivAt (fun u => spin (s u) (θ u))
      (-p*tilt (s t) (θ t)*spin (s t) (θ t)-w*tilt (s t) (θ t)/cone (s t) (θ t)) t := by
  have hp := cone_pos (s t) (θ t)
  convert hθ.sin.div (dcone hs hθ) hp.ne' using 1
  all_goals first | rfl | skip
  simp only [tilt,spin]
  field_simp
  unfold cone
  linear_combination w*sinh (s t)*sin_sq_add_cos_sq (θ t)

end
end Tidal.Frame
