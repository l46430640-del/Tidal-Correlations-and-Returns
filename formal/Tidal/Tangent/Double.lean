import Tidal.Tangent.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

def factor (M V : Mat) (t : ℂ) :=
  8*power (part V)*clearance M^2/(3*(1-‖t‖^2)*‖Critical.third M‖^2)

variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}

/-- Exact positive coefficient when the cubic limit vanishes. -/
theorem double (h : Ray M V t) (hg : special M ≠ 0) (hf : Critical.third V = 0)
    (w : Worst D M P) :
    Critical.order V = 1 ∧ 0 < factor M V t ∧
      Tendsto (fun s => s^2*(‖special (P s)-special M‖/‖special M‖))
        (𝓝[>] 0) (𝓝 (factor M V t)) := by
  have hm : Critical.third M ≠ 0 :=
    fun hu => hg (by simp [special,show Matrix.trace (M^3) = 0 from hu])
  have hh : mixed V ≠ 0 := right_ne_zero_of_mul (Critical.first h.starts hm hf)
  have hw := part_shape h.tide h.null hf hh
  have he : factor M V t = gain M (part V) t / ‖special M‖ := by
    rw [factor,gain,Critical.special_norm,show clearance M^2 = ‖t‖*‖invariant M‖/2
      from by linarith only [h.power_id]]
    have hi := h.visible
    have h₀ := norm_pos_iff.mpr hm
    have hp : 0 < 1-‖t‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h.slope (by decide))
    field_simp
    ring
  rw [he]
  refine ⟨if_pos hf,div_pos (gain_pos h hw) (norm_pos_iff.mpr hg),?_⟩
  simpa only [impact,mul_div_assoc] using (optimal h hf hw w).div_const ‖special M‖

end
end Tidal.Tangent
