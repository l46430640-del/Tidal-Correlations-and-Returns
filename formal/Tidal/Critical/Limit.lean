import Tidal.Critical.Order

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

def coefficient (M V : Mat) (t : ℂ) :=
  6 * scaled V t 0 ^ 2 / invariant M ^ 3

theorem nonzero (he : M-V = t • Vᴴ) (hn : invariant M ≠ 0) (hf : third M ≠ 0) :
    coefficient M V t ≠ 0 := by
  unfold coefficient
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (leading he hf))) (pow_ne_zero _ hn)

theorem asymptotic (h : invariant V = 0) (he : M-V = t • Vᴴ) (hn : invariant M ≠ 0) :
    Tendsto (fun s : ℝ => (s:ℂ)^order V * special (along V t s))
      (𝓝[>] 0) (𝓝 (coefficient M V t)) := by
  have ht : Continuous (fun s => 6 * scaled V t s ^ 2 / invariant M ^ 3) :=
    (continuous_const.mul ((continuous V t).pow 2)).div_const _
  apply (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (identity h he hn hs).symm

theorem diverges (h : invariant V = 0) (he : M-V = t • Vᴴ) (hn : invariant M ≠ 0)
    (hf : third M ≠ 0) : Tendsto (fun s => ‖special (along V t s)‖) (𝓝[>] 0) atTop := by
  have hp : 0 < order V := by unfold order; split <;> decide
  have ht := (asymptotic h he hn).norm
  apply Filter.tendsto_atTop.2
  intro B
  have hx : Tendsto (fun s : ℝ => s^order V*B) (𝓝[>] 0) (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_pow hp.ne',zero_mul] using (hg.pow (order V)).mul_const B
  filter_upwards [self_mem_nhdsWithin,hx.eventually_lt ht (norm_pos_iff.mpr (nonzero he hn hf))]
    with s hs hh
  have hl : 0 < s := hs
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at hh
  exact ((mul_lt_mul_iff_right₀ (pow_pos hl _)).mp hh).le

end
end Tidal.Critical
