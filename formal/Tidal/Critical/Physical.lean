import Tidal.Critical.Relative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

theorem equality (p : Tide M) (hs : ‖invariant M‖ = power M) :
    special M ∈ Complex.ofReal '' Icc (0:ℝ) 1 := by
  obtain ⟨z,hz,hx⟩ := Cost.phase_choice (invariant M)
  have hh := Cost.side_sq M hz
  rw [hx,hs,sub_self,mul_zero,Cost.side,Precision.frobenius] at hh
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hz.symm)
  have he : M = z • Mᴴ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  have hf : special M = star (special M) := calc
    special M = special (z • Mᴴ) := congrArg special he
    _ = special Mᴴ := Tides.units hn _
    _ = _ := by rw [Matrix.conjTranspose,p.sym]; exact Tides.conjugate _
  have hr : (special M).im = 0 := by
    have hi := congrArg Complex.im hf
    rw [Complex.star_def,Complex.conj_im] at hi
    linarith
  refine ⟨(special M).re,?_,Complex.ext rfl hr.symm⟩
  by_contra hc
  have hb : Outside (special M) := by
    simp only [mem_Icc,not_and_or,not_le] at hc
    exact ⟨hr,hc⟩
  exact (p.strict hb).ne hs

theorem regular (p : Tide M) (he : 1 < ‖special M‖) : ∃ V t, Ray M V t := by
  apply ray_of p _ (norm_pos_iff.mp (zero_lt_one.trans he))
  apply (shadow M).lt_of_ne
  intro hh
  obtain ⟨r,hr,hx⟩ := equality p hh
  rw [← hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1] at he
  exact he.not_ge hr.2

theorem outside (p : Tide M) (he : special M ∉ Complex.ofReal '' Icc (0:ℝ) 1) :
    ∃ V t, Ray M V t := by
  refine ray_of p ((shadow M).lt_of_ne fun hh => he (equality p hh)) ?_
  intro hh
  exact he ⟨0,left_mem_Icc.mpr zero_le_one,by rw [Complex.ofReal_zero,hh]⟩

end
end Tidal.Critical
