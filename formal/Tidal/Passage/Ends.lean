import Tidal.Passage.Variation

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def integral (q : ℝ) := log ((q^2+q+1)/(q^2-q+1))
def lip (a : Train) (i : ℕ) (δ : ℝ) := 2*exp (-width a i)/δ

theorem ideal (a : Train) (i : ℕ) :
    potential a i 1 - potential a i (-1) = integral (Q a i) := by
  have hh := (a.vpos i).trans (a.vlt i)
  have hl := hh.trans_le (potential_pos a i (x := 1) (by simp))
  have hr := hh.trans_le (potential_pos a i (x := -1) (by simp))
  have hq := zero_lt_one.trans (high a i)
  have hv := a.vpos i
  have he : Q a i^2*a.v i+a.v i = 2*a.H i*Q a i := by
    have hs := sum a i
    unfold ratio at hs
    field_simp at hs
    linarith only [hs]
  rw [potential,potential,neg_sub_neg,← log_div hr.ne' hl.ne',integral]
  congr 1
  apply (div_eq_div_iff hl.ne' (by nlinarith [sq_nonneg (Q a i-1)] : Q a i^2-Q a i+1 ≠ 0)).mpr
  unfold gate
  linear_combination 2*he

theorem scale_limit (a : Train) (δ : ℝ) : Tendsto (fun i => lip a i δ) atTop (𝓝 0) := by
  simpa [lip,Function.comp_def] using
    ((tendsto_exp_neg_atTop_nhds_zero.comp (tall a)).const_mul 2).div_const δ

namespace Band
variable (h : Band a i)
include h

theorem low (hd : 0 < δ) (hs : δ ≤ |sin θ|) :
    |level a i θ (incoming a i)-(-1)| ≤ lip a i δ := by
  let t := incoming a i
  have he : |a.o.s t| = width a i := by unfold t; rw [h.left.2,abs_neg,abs_dir,abs_of_pos h.wide]
  have hp : -dir a i = 1 ∨ -dir a i = -1 := by
    rcases (orientation a i).1 with hx|hx <;> simp [hx]
  have hl : -dir a i*a.o.s t = |a.o.s t| := by rw [he,neg_mul]; exact (congrArg Neg.neg h.edges.1).trans (neg_neg _)
  have hh := rim (θ := θ) hp hl
  rw [he] at hh
  have hu : |level a i θ t - (-1)| = |tilt (a.o.s t) θ- -dir a i| := by
    conv_rhs => rw [← abs_dir a i,mul_sub]
    rcases (orientation a i).1 with hx|hx <;> simp [level,hx]
  rw [hu,lip,le_div_iff₀' hd]
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hh

theorem high (hd : 0 < δ) (hs : δ ≤ |sin θ|) :
    |level a i θ (outgoing a i)-1| ≤ lip a i δ := by
  let t := outgoing a i
  have he : |a.o.s t| = width a i := by unfold t; rw [h.right.2,abs_dir,abs_of_pos h.wide]
  have hl : dir a i*a.o.s t = |a.o.s t| := by rw [he]; exact h.edges.2
  have hh := rim (θ := θ) (orientation a i).1 hl
  rw [he] at hh
  have hu : |level a i θ t - 1| = |tilt (a.o.s t) θ-dir a i| := by
    conv_rhs => rw [← abs_dir a i,mul_sub]
    rcases (orientation a i).1 with hx|hx <;> simp [level,hx]
  rw [hu,lip,le_div_iff₀' hd]
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hh

end Band

end
end Tidal.Passage
