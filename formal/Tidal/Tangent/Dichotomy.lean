import Tidal.Tangent.Double
import Tidal.Tangent.Example

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

def degree (V : Mat) : ℕ := if Critical.third V = 0 then 2 else 3

def coefficient (M V : Mat) (t : ℂ) :=
  if Critical.third V = 0 then factor M V t else (‖Critical.third V‖/‖Critical.third M‖)^2

/-- Covers arbitrary closed report classes containing all symmetric
trace-free matrices, with independent changes at every radius. -/
theorem classification (p : Tide M) (he : special M ∉ Complex.ofReal '' Icc (0:ℝ) 1) :
    ∃ V t, Ray M V t ∧ 0 < coefficient M V t ∧
      ∀ (D : ℝ → Guard.Reports) (P : ℝ → Mat), Worst D M P →
        Tendsto (fun s => s^degree V*(‖special (P s)-special M‖/‖special M‖))
          (𝓝[>] 0) (𝓝 (coefficient M V t)) := by
  have hg : special M ≠ 0 := fun h =>
    he ⟨0,left_mem_Icc.mpr zero_le_one,by rw [Complex.ofReal_zero,h]⟩
  obtain ⟨V,t,h⟩ := Critical.outside p he
  refine ⟨V,t,h,?_⟩
  by_cases hf : Critical.third V = 0
  · obtain ⟨_,hw,_⟩ := Critical.maximizers h (fun _ => Guard.Reports.all)
    simp only [coefficient,degree,if_pos hf]
    exact ⟨(double h hg hf hw).2.1,fun _ _ w => (double h hg hf w).2.2⟩
  have hm : Critical.third M ≠ 0 :=
    fun hu => hg (by simp [special,show Matrix.trace (M^3) = 0 from hu])
  simp only [coefficient,degree,if_neg hf]
  exact ⟨sq_pos_of_pos (div_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hm)),
    fun _ _ w => Critical.relative h w hg⟩

theorem arbitrarily_high :
    Tendsto (fun x => (special (family x)).re) (𝓝[>] 0) atBot := by
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := ((((hz.const_sub 1).pow 2).const_mul 27).div_const 128)
  have hh := ht.pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
  apply (tendsto_neg_atTop_atBot.comp hh).congr
  intro x
  simp only [Function.comp_apply,formula,Complex.ofReal_re]
  ring

end
end Tidal.Tangent
