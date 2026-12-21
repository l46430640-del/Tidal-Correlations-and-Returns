import Tidal.Projection.Foot
import Tidal.Critical.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

def sample : Mat := !![1,Complex.I,1; Complex.I,-1,Complex.I; 1,Complex.I,0]
def family (x : ℝ) := normal sample (-(x:ℂ))

theorem sample_data :
    Tide sample ∧ invariant sample = 0 ∧ Critical.third sample = 0 ∧
      power sample = 8 ∧ mixed sample = 4 := by
  have he : sample^2 = !![1,Complex.I,0; Complex.I,-1,0; 0,0,0] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [sample,sq,Matrix.mul_apply,Fin.sum_univ_succ,Complex.I_mul_I]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  · simp [sample,Matrix.trace,Fin.sum_univ_succ]
  · rw [invariant,he]
    simp [Matrix.trace,Fin.sum_univ_succ]
  · rw [Critical.third,pow_succ sample 2,he]
    norm_num [sample,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Complex.I_mul_I]
  · norm_num [sample,power,Fin.sum_univ_succ]
  rw [mixed,he]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  norm_num [sample,Fin.sum_univ_succ,Complex.I_mul_I]

theorem formula (x : ℝ) :
    special (family x) = Complex.ofReal (-27*(1-x)^2/(128*x)) := by
  obtain ⟨_,hn,hf,hp,hb⟩ := sample_data
  change 6*Critical.third (family x)^2/invariant (family x)^3 = _
  rw [family,Critical.cubic,Critical.quadratic hn,hf,hp,hb]
  by_cases he : x = 0
  · simp [he]
  have := Complex.ofReal_ne_zero.mpr he
  push_cast
  simp only [star_ofNat,star_zero]
  field_simp
  ring

theorem example_ray (hx : x ∈ Ioo (0:ℝ) 1) :
    Tide (family x) ∧ Ray (family x) sample (-(x:ℂ)) ∧
    (special (family x)).re < 0 ∧ Critical.third sample = 0 := by
  obtain ⟨ht,hn,hf,_,_⟩ := sample_data
  have hs : (special (family x)).re < 0 := by
    rw [formula,Complex.ofReal_re]
    have h₁ := hx.1
    have h₂ := sub_pos.mpr hx.2
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
  have he : special (family x) ∉ Complex.ofReal '' Icc (0:ℝ) 1 := by
    rintro ⟨a,ha,he⟩
    rw [← he,Complex.ofReal_re] at hs
    exact hs.not_ge ha.1
  have hd : Tide (family x) := Critical.valid ht _
  obtain ⟨V,t,hv⟩ := Critical.outside hd he
  have hp := hv.visible.trans_le (shadow _)
  have h₀ : family x-sample = (-(x:ℂ)) • sampleᴴ := by rw [family,normal,neg_smul,sub_neg_eq_add,add_sub_cancel_left]
  have h₁ : ‖-(x:ℂ)‖ < 1 := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1];exact hx.2
  obtain ⟨h₂,h₃⟩ := Projection.restore hn h₀ h₁ hp
  obtain ⟨h₄,h₅⟩ := Projection.restore hv.null hv.starts hv.slope hp
  rw [← h₄,h₂,← h₅,h₃] at hv
  exact ⟨hd,hv,hs,hf⟩

end
end Tidal.Tangent
