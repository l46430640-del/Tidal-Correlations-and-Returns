import Tidal.Surge.Drift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Pulse

def depth (a : Train) (i : ℕ) := a.d (i-1)
def width (a : Train) (i : ℕ) := log (depth a i)/8
def small (a : Train) (i : ℕ) := exp (-3*width a i)

theorem depth_pos (a : Train) (i : ℕ) : 0 < depth a i := a.o.amp_pos (a.starts _)

theorem tall (a : Train) : Tendsto (width a) atTop atTop :=
  (tendsto_log_atTop.comp (a.o.amplitude.comp
    ((Orbit.sequence_atTop a.chain).comp (tendsto_sub_atTop_nat 1)))).atTop_div_const
      (by norm_num : (0:ℝ) < 8)

theorem small_limit (a : Train) : Tendsto (small a) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tall a).const_mul_atTop_of_neg (by norm_num : (-3:ℝ) < 0))

theorem height_unit (a : Train) (i : ℕ) :
    exp (width a i)^2 = depth a i * small a i^2 := by
  have hd := exp_log (depth_pos a i)
  rw [small,sq,sq,← exp_add,← exp_add]
  conv_rhs => lhs; rw [← hd]
  rw [← exp_add]
  congr 1
  unfold width
  ring

theorem depth_lower (ht : t ∈ arc a i) :
    depth a i ≤ a.o.amp (min (a.z i) t) :=
  a.o.amp_le (a.starts _) (le_min ((zeroes a).monotone (Nat.sub_le ..)) (arc_slot ht).1)

theorem bounded (hs : |a.o.s t| ≤ width a i) :
    sinh (a.o.s t)^2 ≤ cosh (a.o.s t)^2 ∧
    cosh (a.o.s t)^2 ≤ depth a i * small a i^2 := by
  have hl : cosh (a.o.s t) ≤ exp (width a i) := by
    rw [← cosh_abs]
    refine le_trans ?_ (exp_le_exp.mpr hs)
    rw [← sinh_add_cosh]
    exact le_add_of_nonneg_left (sinh_nonneg_iff.mpr (abs_nonneg _))
  rw [← height_unit]
  exact ⟨by linarith [cosh_sq_sub_sinh_sq (a.o.s t)],
    pow_le_pow_left₀ (cosh_pos _).le hl _⟩

theorem drift (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ width a i) :
    a.v i - |a.o.p t| ≤ a.v i * small a i^2 := by
  have hb := bounded hs
  have hl := speed_change ht (depth_pos a i) (depth_lower ht)
  have hn := a.vpos i
  have h₁ : a.v i^2-a.o.p t^2 ≤ a.v i^2 * small a i^2 := by
    apply le_of_mul_le_mul_left _ (depth_pos a i)
    linarith only [hl,mul_le_mul_of_nonneg_left (hb.1.trans hb.2) (sq_nonneg (a.v i))]
  apply le_of_mul_le_mul_left _ hn
  rw [← sq_abs (a.o.p t)] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right (speed_upper ht) (abs_nonneg (a.o.p t))]

theorem loss (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ width a i) :
    |a.o.p t / a.o.p (a.z i)-1| ≤ small a i^2 ∧
    |a.o.h t / a.H i-1| ≤ small a i^2/2 := by
  have hv := a.vpos i
  have hh := a.vlt i
  have hh' := hv.trans hh
  have hd := drift ht hs
  have hp := oriented_speed ht
  have he := (orientation a i).2.1
  have hq : a.o.p t/a.o.p (a.z i) = |a.o.p t|/a.v i := by
    rw [← hp,← he,mul_div_mul_left _ _ (show dir a i ≠ 0 by
      rcases (orientation a i).1 with h|h <;> simp [h])]
  rw [hq,div_sub_one hv.ne',abs_div,abs_of_pos hv,abs_of_nonpos (sub_nonpos.mpr (speed_upper ht)),
    div_sub_one hh'.ne',abs_div,abs_of_pos hh',div_le_iff₀ hv,div_le_iff₀ hh']
  constructor
  · linarith only [hd]
  linarith only [hd,energy_change ht,mul_le_mul_of_nonneg_right hh.le (sq_nonneg (small a i))]

end
end Tidal.Surge
