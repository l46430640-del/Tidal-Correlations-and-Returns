import Tidal.Critical.Line

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

def order (V : Mat) : ℕ := if third V = 0 then 1 else 3

def scaled (V : Mat) (t : ℂ) (s : ℝ) :=
  if third V = 0 then 3*t*mixed V + 3*s*t^2*star (mixed V)
  else third (along V t s)

theorem continuous (V : Mat) (t : ℂ) : Continuous (fun s => scaled V t s) := by
  by_cases h : third V = 0 <;> simp only [scaled,h,↓reduceIte]
  · fun_prop
  simp only [along,cubic]
  fun_prop

theorem leading (he : M-V = t • Vᴴ) (hf : third M ≠ 0) : scaled V t 0 ≠ 0 := by
  by_cases h : third V = 0
  · simpa only [scaled,if_pos h,Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
      using first he hf h
  simpa only [scaled,if_neg h,along,Complex.ofReal_zero,zero_mul,normal,neg_zero,
    zero_smul,sub_zero] using h

theorem identity (h : invariant V = 0) (he : M-V = t • Vᴴ)
    (hn : invariant M ≠ 0) (hs : 0 < s) :
    (s:ℂ)^order V * special (along V t s) = 6*scaled V t s ^ 2 / invariant M ^ 3 := by
  change (s:ℂ)^order V * (6*third (along V t s)^2/invariant (along V t s)^3) = _
  rw [along,linear h he]
  have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
  by_cases hc : third V = 0
  · rw [order,if_pos hc,scaled,if_pos hc,cubic,hc,star_zero]
    field_simp
    ring
  rw [order,if_neg hc,scaled,if_neg hc,along]
  field_simp

end
end Tidal.Critical
