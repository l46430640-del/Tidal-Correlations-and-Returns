import Tidal.Transits.Offset

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage Surge

def cost (a : Train) (i : ℕ) (δ : ℝ) := 4*width a i*small a i/δ

theorem loss (hi : Band a i) (hd : 0 < δ) :
    0 < cost a i δ ∧ cost a i δ ≤ 4*exp (-2*width a i)/δ := by
  have hp := hi.wide
  rw [cost,Surge.small]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ hd.le⟩
  rw [show -2*width a i = width a i + -3*width a i by ring,exp_add,← mul_assoc]
  gcongr
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem relative_bound (hi : Band a i) (h : Travel a i γ δ) :
    let x := γ (incoming a i)
    |measured a i γ-Passage.impulse a i x| ≤ (exp (2*cost a i δ)-1)*Passage.impulse a i x := by
  have hl := left_mem_Icc.mpr hi.ordered.le
  apply relative hi (h.off hl) h.motion
  intro t ht
  refine ⟨h.off ht,(h.shifts hl ht ht.1).trans (div_le_div_of_nonneg_right ?_ h.positive.le)⟩
  have hh := Travel.optical hl ht ht.1 hi
  have hs := rise a i (hi.between ht).arc hi.right.1.arc ht.2
  dsimp only at hs
  rw [hi.edges.2] at hs
  rw [hi.edges.1] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hs (show 0 < small a i from exp_pos _).le]

theorem control (a : Train) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ : ℝ → ℝ, Travel a i γ δ →
      |measured a i γ-integral (Q a i)| ≤
        32*err a i+2*lip a i δ+12*cost a i δ := by
  have hl := (((vanishing a).const_mul 32).add ((scale_limit a δ).const_mul 2))
  rw [mul_zero,mul_zero,add_zero] at hl
  have hs := ((tendsto_exp_atBot.comp ((tall a).const_mul_atTop_of_neg
    (by norm_num : (-2:ℝ) < 0))).const_mul 4).div_const δ
  rw [mul_zero,zero_div] at hs
  filter_upwards [bands a,hl.eventually_le_const one_pos,
    hs.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi h1 h2 γ h
  have hx := hi.normal hd (h.stays _ (left_mem_Icc.mpr hi.ordered.le))
  have hu := (loss hi hd).2.trans h2
  have hp := (loss hi hd).1
  have hb := abs_exp_sub_one_le (show |2*cost a i δ| ≤ 1 by
    rw [abs_of_pos (by positivity : 0 < 2*cost a i δ)]
    linarith only [hu])
  have he := one_le_exp_iff.mpr (by positivity : 0 ≤ 2*cost a i δ)
  rw [abs_of_pos (by positivity : 0 < 2*cost a i δ)] at hb
  have hb' : Passage.impulse a i (γ (incoming a i)) ≤ 3 := by
    linarith only [h1,(abs_le.mp hx).2,bounded (high a i),log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<3)]
  have hm := (relative_bound hi h).trans (mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr he))
  refine (abs_sub_le _ (Passage.impulse a i (γ (incoming a i))) _).trans ?_
  linarith only [hm,(abs_le.mp hb).2,hx]

end
end Tidal.Transits
