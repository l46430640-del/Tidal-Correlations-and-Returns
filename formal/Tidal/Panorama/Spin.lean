import Tidal.Passage.Ends

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

theorem cone (t θ : ℝ) : sin θ^2*exp |t| ≤ 4*Frame.cone t θ := by
  rw [Frame.cone,cosh_eq,sinh_eq]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    linarith only [mul_nonneg (sq_nonneg (1-cos θ)) (exp_pos t).le,
      mul_nonneg (by linarith only [neg_one_le_cos θ] : 0 ≤ 1+cos θ) (exp_pos (-t)).le,
      congrArg (· * exp t) (sin_sq_add_cos_sq θ)]
  rw [abs_of_nonpos ht]
  linarith only [mul_nonneg (sq_nonneg (1+cos θ)) (exp_pos (-t)).le,
    mul_nonneg (sub_nonneg.mpr (cos_le_one θ)) (exp_pos t).le,
    congrArg (· * exp (-t)) (sin_sq_add_cos_sq θ)]

theorem spin_bound (t θ : ℝ) :
    |sin θ| * |spin t θ| ≤ 4*exp (-|t|) := by
  rw [spin,abs_div,abs_of_pos (cone_pos ..),← mul_div_assoc,← sq,sq_abs,exp_neg,
    ← div_eq_mul_inv,div_le_div_iff₀ (cone_pos ..) (exp_pos _)]
  exact cone t θ

theorem edges (ht : |a.o.s t| = width a i) (hu : h = 1 ∨ h = -1)
    (he : h*a.o.s t = |a.o.s t|) (hd : 0 < δ) (hs : δ ≤ |sin θ|) :
    max |tilt (a.o.s t) θ-h| |spin (a.o.s t) θ-0| ≤ 2*lip a i δ := by
  rw [sub_zero,lip,← mul_div_assoc,le_div_iff₀' hd,← ht,mul_max_of_nonneg _ _ hd.le]
  refine max_le ((mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ((Pulse.rim hu he).trans ?_))
    ((mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ((spin_bound ..).trans ?_))
  · linarith only [exp_pos (-|a.o.s t|)]
  exact le_of_eq (by ring)

end
end Tidal.Panorama
