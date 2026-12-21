import Tidal.Critical.Worst

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

variable {D : ℝ → Guard.Reports} {P : ℝ → Mat}

theorem relative (h : Ray M V t) (w : Worst D M P) (he : special M ≠ 0) :
    Tendsto (fun s => s^3*(‖special (P s)-special M‖/‖special M‖)) (𝓝[>] 0)
      (𝓝 ((‖third V‖/‖third M‖)^2)) := by
  have hn : ‖third M‖ ≠ 0 := (norm_pos_iff.mpr (show third M ≠ 0 from fun hh =>
    he (by simp [special,show Matrix.trace (M^3) = 0 from hh]))).ne'
  have hh : constant M V/‖special M‖ = (‖third V‖/‖third M‖)^2 := by
    rw [constant,special_norm]
    have hp := h.visible.ne'
    field_simp
  rw [← hh]
  simpa only [response,mul_div_assoc] using (limit_worst h w).div_const ‖special M‖

theorem maximizers (h : Ray M V t) (D : ℝ → Guard.Reports) :
    ∃ P : ℝ → Mat, Worst D M P ∧ Tendsto P (𝓝[>] 0) (𝓝 V) := by
  let P (s : ℝ) := if hs : 1-s ∈ Ico (0:ℝ) 1 then (h.maximum hs (D s)).choose else V
  have hw : Worst D M P := by
    filter_upwards [small] with s hs
    simp only [P,dif_pos hs.2]
    exact (h.maximum hs.2 (D s)).choose_spec
  exact ⟨P,hw,converges h hw⟩

end
end Tidal.Critical
