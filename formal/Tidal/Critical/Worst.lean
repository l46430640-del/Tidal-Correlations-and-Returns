import Tidal.Critical.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}
def numerator (N : Mat) := 6*‖third N‖^2

theorem continuous_numerator : Continuous numerator := by
  have ht : Continuous third := (continuous_id.pow 3).matrix_trace
  exact continuous_const.mul (ht.norm.pow 2)

theorem approach (V : Mat) (t : ℂ) : Tendsto (along V t) (𝓝[>] 0) (𝓝 V) := by
  have hc : Continuous (fun s : ℝ => V - (-((s:ℂ)*t)) • Vᴴ) := by fun_prop
  have he := hc.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [Complex.ofReal_zero,zero_mul,neg_zero,zero_smul,sub_zero] at he
  exact he

variable (h : Ray M V t) (w : Worst D M P)
include h w

theorem limit_worst :
    Tendsto (fun s => response M (P s) s) (𝓝[>] 0) (𝓝 (constant M V)) := by
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (hz.pow 3).mul_const ‖special M‖
  norm_num at he
  have hl := ((continuous_numerator.continuousAt.tendsto.comp (approach V t)).div_const
    (‖invariant M‖^3)).sub he
  rw [sub_zero] at hl
  have hb := (((hz.div_const 2).const_sub 1).mul_const ‖invariant M‖).pow 3
  rw [zero_div,sub_zero,one_mul] at hb
  have hu := ((continuous_numerator.continuousAt.tendsto.comp (converges h w)).div hb
    (pow_ne_zero 3 h.visible.ne')).add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [small,w] with s hs hw
    obtain ⟨ht,hd,_⟩ := h.path s ⟨hs.1,by linarith only [hs.2.1]⟩
    have ht' := hw.2.2.2 _ ((D s).tides _ ht) hd.le
    change constant M (along V t s) - _ ≤ _
    rw [← trial h hs.1,← mul_sub,response]
    exact mul_le_mul_of_nonneg_left ((norm_sub_norm_le ..).trans ht') (pow_nonneg hs.1.le _)
  filter_upwards [small,w] with s hs hw
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (pow_nonneg hs.1.le 3))
  rw [mul_add]
  exact add_le_add (upper h hs.2 hw.2.1) le_rfl

end
end Tidal.Critical
