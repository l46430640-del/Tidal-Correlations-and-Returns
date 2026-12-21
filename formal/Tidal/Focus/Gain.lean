import Tidal.Focus.Shear
import Tidal.Focus.Collar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {c L η q G : ℝ} {x p : V} {i : I}

def gain (k c : ℝ) := √(4+(c/k)^2)-2

theorem gain_pos (hk : 0 < k) (hc : 0 < c) : 0 < gain k c := by
  unfold gain
  rw [sub_pos,lt_sqrt (by norm_num)]
  nlinarith only [sq_pos_of_pos (show 0 < c/k by positivity)]

theorem price {f : ℝ} (hk : 0 < k) (hc : 0 < c) (hq : 0 < q)
    (hf : 1 ≤ k*f) (he : (d*f-2*q)^2/2+(c*q*f)^2/2 ≤ q*G) :
    gain k c*d*f ≤ G := by
  have ht : c/k ≤ c*f := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hf hc.le]
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ c/k) ht 2
  have hr := sq_sqrt (show 0 ≤ 4+(c/k)^2 by positivity)
  apply le_of_mul_le_mul_left _ hq
  unfold gain
  linarith only [he,mul_le_mul_of_nonneg_left hb (sq_nonneg q),
    congrArg (q^2*·) hr,
    sq_nonneg (d*f-√(4+(c/k)^2)*q)]

theorem lower_cost (s : Model) (A : ℝ) (hd : 0 < d) (x p : V) (i : I)
    (hc : 0 < c) (hh : c*s.N (point A d (i,x i)) ≤ s.D (point A d (i,x i))) :
    let S := base s A hd
    let w := S.speed x p i
    let f := S.left x p i
    (d*f-2*w)^2/2+(c*w*f)^2/2 ≤ w * S.saving (field A d d (logRate s)) d x p i := by
  let S := base s A hd
  let F := field A d d (logRate s)
  let z := point A d (i,x i)
  let v := vertical p i
  have hu := pow_le_pow_left₀ (show 0 ≤ c*s.N z from (mul_pos hc (s.Npos _)).le) hh 2
  have h₀ : (c * S.speed x p i)^2/2 ≤ S.remainder F d i (x i) (lateral p i) v := by
    rw [show S.remainder F d i (x i) (lateral p i) v = _ from trace s hd A i (x i) _ _ (unit p i)]
    change (c*(d*s.N z*v))^2/2 ≤ d^2 * shear s z (lateral p i) v
    unfold shear
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (d*v)),
      mul_nonneg (sq_nonneg d) (add_nonneg (sq_nonneg (1+w s.g.v z+lateral p i*y s.g.v z))
        (sq_nonneg (u s.g.v z+lateral p i*AreaWave.z s.g.v z)))]
  dsimp only
  rw [mul_comm _ ((base s A hd).saving _ d x p i),Strip.saving,ratio_mul,Strip.extra]
  simp only [ContinuousMap.coe_mk]
  apply add_le_add le_rfl
  rw [mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)

end
end Tidal.Focus
