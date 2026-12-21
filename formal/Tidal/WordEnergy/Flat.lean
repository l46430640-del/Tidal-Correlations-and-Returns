import Tidal.WordEnergy.Density

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


namespace Line
variable (D E : Line)

theorem compare (d : ℕ+) (hy : y ≤ 1) (ht : 0 ≤ t) :
    (D.step d).atPoint y ≤ (1+1/(d:ℝ)) * (D.step d).atPoint t := by
  have hd : 0 < (d:ℝ) := by positivity
  have hq := D.pos
  have hp := D.nonneg
  simp only [step,atPoint]
  field_simp
  linarith only [mul_nonneg hq.le ht,mul_nonneg (mul_nonneg hd.le hq.le) ht,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hd.le hq.le),hp]

theorem product (d : ℕ+) (hy : y ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    (D.step d).atPoint y * (E.step d).atPoint y ≤
      (1+1/(d:ℝ))^2 * ((D.step d).atPoint t * (E.step d).atPoint t) := by
  linarith only [mul_le_mul (D.compare d hy.2 ht) (E.compare d hy.2 ht) ((E.step d).positive hy.1).le
    (mul_nonneg (by positivity) ((D.step d).positive ht).le)]

theorem range (d : ℕ+) (hy : y ∈ Icc (0:ℝ) 1) :
    1/(1+1/(d:ℝ))^2 ≤ (D.step d).mass (E.step d) y ∧
    (D.step d).mass (E.step d) y ≤ (1+1/(d:ℝ))^2 := by
  let K := (1+1/(d:ℝ))^2
  have hK : 0 < K := by unfold K; positivity
  have he (c : ℝ) : (∫ _ in Ioo (0:ℝ) 1, c) = c := by simp [Measure.real,Real.volume_Ioo]
  constructor
  · refine (he (1/K)).symm.le.trans ?_
    refine setIntegral_mono_on (integrableOn_const (by simp : volume (Ioo (0:ℝ) 1) ≠ ⊤))
      ((D.step d).integrable (E.step d) y) measurableSet_Ioo fun t ht => ?_
    rw [factor,div_le_div_iff₀ hK
      (mul_pos ((D.step d).positive ht.1.le) ((E.step d).positive ht.1.le))]
    rw [one_mul,mul_comm _ K]
    exact D.product E d (Ioo_subset_Icc_self ht) hy.1
  refine le_trans ?_ (he K).le
  refine setIntegral_mono_on ((D.step d).integrable (E.step d) y)
    (integrableOn_const (by simp : volume (Ioo (0:ℝ) 1) ≠ ⊤)) measurableSet_Ioo fun t ht => ?_
  rw [factor,div_le_iff₀
    (mul_pos ((D.step d).positive ht.1.le) ((E.step d).positive ht.1.le))]
  exact D.product E d hy ht.1.le
end Line

theorem flatten (hx : Point x) (k : ℕ) :
    |log (adjustment x (k+1))| ≤ 2*(1/(digit x k:ℝ)) := by
  have hy : tail x (k+1) ∈ Ioo (0:ℝ) 1 := (hx.iter (k+1)).1
  have h : 0 < (digits x k : ℝ) := by positivity
  obtain ⟨ha,hb⟩ := (first x k).range (second x k) (digits x k) (Ioo_subset_Icc_self hy)
  have h₁ := log_le_log (by positivity) ha
  have h₂ := log_le_log ((show 0 < 1/(1+1/(digits x k:ℝ))^2 by positivity).trans_le ha) hb
  change |log ((first x k).step (digits x k) |>.mass ((second x k).step (digits x k))
    (tail x (k+1)))| ≤ _
  rw [one_div,log_inv,log_pow] at h₁
  rw [log_pow] at h₂
  push_cast at h₁ h₂
  rw [abs_le,← hx.nat_digit]
  have hh := log_le_sub_one_of_pos (by positivity : 0 < 1+1/(digits x k:ℝ))
  constructor <;> linarith only [h₁,h₂,hh]

end
end Tidal.WordEnergy
