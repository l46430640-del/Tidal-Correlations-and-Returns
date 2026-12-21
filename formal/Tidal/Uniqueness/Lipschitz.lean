import Tidal.Uniqueness.Scale

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

def push (s x u : ℝ) := sin x*tanh s/2/red s x u

theorem push_le (s x u : ℝ) : |push s x u| ≤ 1 := by
  rw [push,abs_div,abs_of_pos (red_pos s x u),div_le_one (red_pos ..),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [red_x s x u]

theorem dx (s x u : ℝ) :
    HasDerivAt (fun y => red s y u) (push s x u) x := by
  convert! ((((hasDerivAt_id' x).cos.mul_const (tanh s)).const_sub
    (u^2+1)).sqrt (by linarith [delta_pos s x,sq_nonneg u])) using 1
  simp only [push,red]
  ring

theorem du (s x u : ℝ) : HasDerivAt (red s x) (u/red s x u) u := by
  convert! (((((hasDerivAt_id' u).pow 2).add_const (1:ℝ)).sub_const (cos x*tanh s)).sqrt
    (by simp only [Pi.pow_apply]; linarith [delta_pos s x,sq_nonneg u])) using 1
  simp only [red,Pi.pow_apply]
  ring

theorem speed_le (s x u : ℝ) : |u/red s x u| ≤ 1 := by
  rw [abs_div,abs_of_pos (red_pos ..),div_le_one (red_pos ..)]
  exact red_u ..

theorem abs_change {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (he : ∀ x, |g x| ≤ 1) (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := 1) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x _ => by simpa using he x) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ y) (mem_univ x)
  simpa using h

theorem red_change (s x y u v : ℝ) : |red s x u-red s y v| ≤ |x-y|+|u-v| := by
  apply (abs_sub_le _ (red s x v) _).trans
  rw [add_comm |x-y|]
  exact add_le_add (abs_change (du s x) (speed_le s x) u v)
    (abs_change (fun z => dx s z v) (fun z => push_le s z v) x y)

theorem quotient (s x y u v : ℝ) {D a b : ℝ} (hD : 0 < D) (h : 1 ≤ D*red s x u)
    (hb : |b/red s y v| ≤ 1) (ha : |a-b| ≤ |x-y|+|u-v|) :
    |a/red s x u-b/red s y v| ≤ 2*D*(|x-y|+|u-v|) := by
  have hh := red_pos s x u
  have hj := red_pos s y v
  have hl : |a/red s x u-b/red s y v| * red s x u ≤ 2*(|x-y|+|u-v|) := by
    rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,show (a/red s x u-b/red s y v)*red s x u =
      a-b-b/red s y v*(red s x u-red s y v) by field_simp; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [ha,mul_le_mul hb (red_change s x y u v) (abs_nonneg _) zero_le_one]
  linarith only [mul_le_mul_of_nonneg_left hl hD.le,
    mul_le_mul_of_nonneg_left h (abs_nonneg (a/red s x u-b/red s y v))]

theorem push_change (s x y u v : ℝ) {D : ℝ} (hD : 0 < D) (h : 1 ≤ D*red s x u) :
    |push s x u-push s y v| ≤ 2*D*(|x-y|+|u-v|) := by
  apply quotient s x y u v hD h (push_le s y v)
  rw [← sub_div,← sub_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  linarith only [mul_le_of_le_one_right (abs_nonneg (sin x-sin y)) (abs_tanh s).le,
    abs_sin_sub_sin_le x y,abs_nonneg (x-y),abs_nonneg (u-v)]

end
end Tidal.Uniqueness
