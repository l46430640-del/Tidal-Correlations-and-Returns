import Tidal.Critical.Normal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

def along (V : Mat) (t : ℂ) (s : ℝ) := normal V (s*t)

theorem segment (he : M-V = t • Vᴴ) (s : ℝ) :
    M-along V t s = ((1-s:ℝ):ℂ) • (M-V) := by
  rw [along,normal,neg_smul,mul_smul,← he,Complex.ofReal_sub,Complex.ofReal_one,
    sub_smul,one_smul]
  abel

theorem position (he : M-V = t • Vᴴ) (hs : s ≤ 1) :
    weight (M-along V t s) = (1-s)*weight (M-V) := by
  rw [segment he,Precision.frobenius,Precision.frobenius,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs)]

theorem clear (h : invariant V = 0) (he : M-V = t • Vᴴ)
    (hn : invariant M ≠ 0) (hs : 0 < s) : invariant (along V t s) ≠ 0 := by
  rw [along,linear h he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hn

theorem first (he : M-V = t • Vᴴ) (hf : third M ≠ 0) (hv : third V = 0) :
    3*t*mixed V ≠ 0 := by
  rw [← original he,cubic,hv,star_zero] at hf
  intro hh
  rcases mul_eq_zero.mp hh with ht|hb
  · have ht' := (mul_eq_zero.mp ht).resolve_left (by norm_num)
    simp [ht'] at hf
  simp [hb] at hf

end
end Tidal.Critical
