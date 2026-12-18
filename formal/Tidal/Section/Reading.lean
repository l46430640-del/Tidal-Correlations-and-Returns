import Tidal.Section.Slope

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

variable {u : Base} {l m σ e : ℝ}

theorem secant (hu : u 1 ≠ 0) (l m : ℝ) :
    |r u m-r u l| ≤ |m-l| := by
  obtain ⟨x,_,he⟩ := Pulse.mean (t := l) (u := m)
    (g := fun x => r u x*slope u x) (fun x _ => derivative u x)
  obtain ⟨hp,hx⟩ := r_mem hu x
  rw [he,abs_mul,abs_mul,abs_of_pos hp]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ hx.le (abs_nonneg _) (slope_le _ _).le)

theorem close (hs : σ = 1 ∨ σ = -1)
    (hd : Selection.datum u l ∈ Selection.side σ)
    (h : tanh (Xi (u 0)/2) ≤ |slope u l|) :
    |slope u l + σ| ≤ 2*exp (-Xi (u 0)) := by
  have ht : 1-tanh (Xi (u 0)/2) ≤ 2*exp (-Xi (u 0)) := by
    rw [tanh_eq,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    have he : exp (-Xi (u 0))*exp (Xi (u 0)/2) = exp (-(Xi (u 0)/2)) := by
      rw [← exp_add]; congr 1; ring
    linarith only [he,mul_pos (exp_pos (-Xi (u 0))) (exp_pos (-(Xi (u 0)/2)))]
  have hf : σ * slope u l ≤ 0 := by
    rw [slope,← mul_div_assoc]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sqrt_nonneg _)
    change 0 ≤ σ * (2*n (Selection.datum u l)-State.h (Selection.datum u l)) at hd
    unfold force
    linarith
  have hm := abs_lt.mp (slope_le u l)
  refine le_trans ?_ ht
  rcases hs with rfl|rfl
  · rw [abs_of_nonpos (by linarith : slope u l ≤ 0)] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ slope u l+1)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ slope u l)] at h
    rw [abs_of_nonpos (by linarith : slope u l + -1 ≤ 0)]
    linarith

theorem log_secant (hu : u 1 ≠ 0) (hl : |slope u l+σ| ≤ e)
    (hm : |slope u m+σ| ≤ e) :
    |log (r u m)-log (r u l)+σ*(m-l)| ≤ e*|m-l| := by
  obtain ⟨x,hx,he⟩ := Pulse.mean (t := l) (u := m)
    (g := slope u) (fun x _ => log_derivative hu x)
  rw [he,show (m-l)*slope u x + σ*(m-l) = (slope u x+σ)*(m-l) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at hl hm ⊢
  rcases mem_uIcc.mp hx with h|h
  · constructor <;> linarith [slope_anti u h.1,slope_anti u h.2]
  · constructor <;> linarith [slope_anti u h.1,slope_anti u h.2]

end
end Tidal.Section
