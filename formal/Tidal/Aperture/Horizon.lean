import Tidal.Aperture.Fraction
import Tidal.Aperture.Expansion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

variable {C : ℝ}

theorem length_scale (h : Band a i) (u v : ℝ) :
    let w := width a i
    let t := outgoing a i
    let g := fun θ => Frame.base a.o t (turn (dir a i) θ)
    (∫ θ in angle w u..angle w v, g θ)/(∫ θ in (0:ℝ)..2*π, g θ) = fraction w u v := by
  let t := outgoing a i
  let D := a.o.R t*√(a.o.φ t)
  have hp : 0 < D :=
    mul_pos (a.o.rpos h.right.1.active) (sqrt_pos.mpr (a.o.φpos h.right.1.active))
  have he (θ : ℝ) : Frame.base a.o t (turn (dir a i) θ) = D*root (width a i) θ := by
    unfold Frame.base root t
    rw [h.right.2,(rotate (orientation a i).1 _ _).1]
  change (∫ θ in angle (width a i) u..angle (width a i) v, Frame.base a.o t (turn (dir a i) θ)) /
    (∫ θ in (0:ℝ)..2*π, Frame.base a.o t (turn (dir a i) θ)) = _
  simp only [he,intervalIntegral.integral_const_mul]
  exact mul_div_mul_left _ _ hp.ne'

theorem horizon (h : Tidal.Data.Tail a.o C) (hu : u < v) :
    Tendsto (fun i => Tidal.Data.budget a.o (outgoing a i)/
      (angle (width a i) v-angle (width a i) u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => exp (width a i)*Tidal.Data.budget a.o (outgoing a i))
      atTop (𝓝 0) := by
    have hl := (tendsto_exp_neg_atTop_nhds_zero.comp (tall a)).const_mul 2
    rw [mul_zero] at hl
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (exp_pos _).le
      (Tidal.Data.reach_pos _).le) ?_ hl
    filter_upwards [bands a] with i hi
    rw [Tidal.Data.budget,Tidal.Data.reach,mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [area_lower h hi.right.1.arc])) two_pos.le
  have he := ht.div ((arc_limit u v).comp (tall a)) (mul_pos two_pos (sub_pos.mpr hu)).ne'
  rw [zero_div] at he
  exact he.congr fun i => mul_div_mul_left _ _ (exp_pos _).ne'

end
end Tidal.Aperture
