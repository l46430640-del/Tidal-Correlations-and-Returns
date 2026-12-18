import Tidal.Tube.Inverse

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Conditional mass of a slice from the derivative of its endpoints. -/

def density (x : ℝ) := 2*gaussWeight x/speed x

theorem density_pos {x : ℝ} (hx : x ∈ J) : 0 < density x :=
  div_pos (mul_pos two_pos (gaussWeight_pos hx.1.le)) (speed_pos hx)

theorem gauss_interval {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (h : a ≤ b) :
    γ.real (Icc a b) = gaussPrimitive b - gaussPrimitive a := by
  have hl := log_le_log (show 0 < 1+a by linarith [ha.1]) (add_le_add_right h 1)
  rw [← measureReal_congr Ioo_ae_eq_Icc,measureReal_def,Mixing.γ,
    gaussMeasure_Ioo ha.1.le h hb.2.le,ENNReal.toReal_ofReal
      (div_nonneg (sub_nonneg.mpr hl) (log_pos (by norm_num : (1:ℝ)<2)).le)]
  exact sub_div ..

variable {x : ℝ}

def edge (x : ℝ) := gaussPrimitive ∘ level x

theorem small_slice (hx : x ∈ J) :
    ∀ᶠ t in 𝓝[>] 0, Mixing.row (window t) x = edge x t - edge x (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).neg
  filter_upwards [(solves hx).filter_mono nhdsWithin_le_nhds,hn.eventually (solves hx),
    self_mem_nhdsWithin] with t ht hu hp
  have hm := increasing hx
  have ha : level x (-t) ≤ level x t :=
    (hm.le_iff_le hu.1 ht.1).mp (by rw [hu.2,ht.2]; exact neg_le_self (le_of_lt hp))
  have hs : Prod.mk x ⁻¹' window t = Icc (level x (-t)) (level x t) := by
    ext y
    have hh (hy : y ∈ J) : |F x y| ≤ t ↔ y ∈ Icc (level x (-t)) (level x t) := by
      rw [abs_le,mem_Icc,← hm.le_iff_le hu.1 hy,← hm.le_iff_le hy ht.1,hu.2,ht.2]
    exact ⟨fun h => (hh h.2.1).mp h.2.2,fun h => by
      have hy := ordConnected_Ioo.out hu.1 ht.1 h
      exact ⟨hx,hy,(hh hy).mpr h⟩⟩
  rw [Mixing.row,hs]
  exact gauss_interval hu.1 ht.1 ha

theorem slice_limit (hx : x ∈ J) :
    Tendsto (fun t => Mixing.row (window t) x / t) (𝓝[>] 0) (𝓝 (density x)) := by
  have hh := (hasDerivAt_gaussPrimitive hx.1.le).comp_of_eq 0 (level_deriv hx)
    (level_zero hx).symm
  have hh' := hh.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have h := (hh.sub hh').tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  rw [show density x = gaussWeight x * (speed x)⁻¹ -
    gaussWeight x * (speed x)⁻¹ * -1 by unfold density; ring]
  refine h.congr' ?_
  filter_upwards [small_slice hx] with t ht
  simp only [zero_add,smul_eq_mul,Pi.sub_apply,Function.comp_apply,Pi.neg_apply,neg_zero,
    sub_self,sub_zero,ht,edge,div_eq_mul_inv,mul_comm]

end
end Tidal.Tube
