import Tidal.Precision.Null

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical

variable {M V : Mat} {r : ℝ}

private theorem perturb (h : Tide M) (he : invariant M ≠ 0) (p : Tide V)
    (hv : invariant V = 0) (hv' : Matrix.trace (V^3) ≠ 0) (hr : weight (M-V) < r) (B : ℝ) :
    ∃ N : Mat, Tide N ∧ weight (M-N) < r ∧ invariant N ≠ 0 ∧ B < ‖special N‖ := by
  let A := line V M
  have hg : Matrix.trace (atArg A 1^2) ≠ 0 := by rw [line_end]; exact he
  have hw : ∀ᶠ z in 𝓝 (0:ℂ), weight (M - atArg A z) < r := by
    exact (continuous_weight.comp (continuous_const.sub (continuous_arc A))).continuousAt.eventually
      (gt_mem_nhds (by simpa [A] using hr))
  have ha (k : ℕ) : Continuous (fun z => Matrix.trace (atArg A z ^ k)) :=
    ((continuous_arc A).pow k).matrix_trace
  have hf : ∀ᶠ z in 𝓝 (0:ℂ), B * ‖Matrix.trace (atArg A z ^ 2)^3‖ <
      ‖6*Matrix.trace (atArg A z ^ 3)^2‖ := by
    refine (continuous_const.mul ((ha 2).pow 3).norm).continuousAt.eventually_lt
      (continuous_const.mul ((ha 3).pow 2)).norm.continuousAt ?_
    simp [A,show Matrix.trace (V^2) = 0 from hv,hv']
  obtain ⟨z,hz,hu,hd⟩ := ((punctured hg).and (hw.and hf |>.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,p.line h z,hu,hz,?_⟩
  rw [special,norm_div,lt_div_iff₀ (norm_pos_iff.mpr (pow_ne_zero 3 hz))]
  exact hd

theorem blowup (h : Tide M) (he : invariant M ≠ 0) (p : Tide V)
    (hv : invariant V = 0) (hr : weight (M-V) < r) (B : ℝ) :
    ∃ N : Mat, Tide N ∧ weight (M-N) < r ∧ invariant N ≠ 0 ∧ B < ‖special N‖ := by
  obtain ⟨A,ha,he',hd⟩ := null_arc p hv
  have hw : ∀ᶠ z in 𝓝 (0:ℂ), weight (M - atArg A z) < r := by
    exact (continuous_weight.comp (continuous_const.sub (continuous_arc A))).continuousAt.eventually
      (gt_mem_nhds (by simpa [ha] using hr))
  obtain ⟨z,hz,hu⟩ := ((punctured he').and (hw.filter_mono nhdsWithin_le_nhds)).exists
  exact perturb h he (hd z).1 (hd z).2 hz hu B

end
end Tidal.Precision
