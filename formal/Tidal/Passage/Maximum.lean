import Tidal.Passage.Slice
import Tidal.Surge.Gap

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def skew (q : ℝ) := (q+1/q)/2
def phi := (1+√5)/2

theorem order {p q : ℝ} (hp : 1 ≤ p) (hq : p ≤ q) : skew p ≤ skew q := by
  have hl := zero_lt_one.trans_le hp
  have hr := hl.trans_le hq
  unfold skew
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hp (hp.trans hq)))]

theorem skew_eq (a : Train) (i : ℕ) : skew (Q a i) = ratio a i := by
  rw [skew,sum,mul_div_cancel_left₀ _ two_ne_zero]

theorem high_phi : 1 < phi := by
  unfold phi
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sqrt_nonneg 5]

theorem fixed : 1 / Surge.gold = phi := by
  have hp : 0 < Surge.gold := by linarith only [Surge.high]
  rw [div_eq_iff hp.ne',phi,Surge.gold]
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem skew_phi : skew phi = √5/2 := by
  have he : 1/phi = Surge.gold := by rw [← fixed,one_div,one_div,inv_inv]
  rw [skew,he,phi,Surge.gold]; ring

theorem optimum (a : Train) :
    ∃ q ∈ Icc 1 phi, ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun m => Q a (j m)) atTop (𝓝 q) := by
  obtain ⟨j,hj,ht⟩ := exists_seq_tendsto_limsup (lower a) (upper a)
  have h : Tendsto (fun m => Q a (j m)) atTop (𝓝 (1/limsup a.r atTop)) :=
    tendsto_const_nhds.div hj (positive_phase a).ne'
  refine ⟨_,⟨ge_of_tendsto h (.of_forall fun _ => (high a _).le),?_⟩,j,ht,h⟩
  rw [← fixed]
  exact one_div_le_one_div_of_le (by linarith only [Surge.high]) (golden a)

theorem split (a : Train) :
    Tendsto (Q a) atTop (𝓝 phi) ∨
      ∃ q ∈ Icc 1 (√2), ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
        Tendsto (fun m => Q a (j m)) atTop (𝓝 q) := by
  rcases alternative a with hg|hc
  · left
    rw [← fixed]
    exact tendsto_const_nhds.div hg (by linarith only [Surge.high])
  right
  obtain ⟨j,hj,ht⟩ := exists_seq_tendsto_limsup (lower a) (upper a)
  have h : Tendsto (fun m => Q a (j m)) atTop (𝓝 (1/limsup a.r atTop)) :=
    tendsto_const_nhds.div hj (positive_phase a).ne'
  refine ⟨_,⟨ge_of_tendsto h (.of_forall fun _ => (high a _).le),?_⟩,j,ht,h⟩
  rw [div_le_iff₀ (positive_phase a)]
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_le_mul_of_nonneg_left hc (sqrt_nonneg 2)]

end
end Tidal.Passage
