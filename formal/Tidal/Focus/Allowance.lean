import Tidal.Focus.Focusing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {c : ℝ}

theorem twist_bound (s : Model) (q : Point) : s.D q < 2*s.sum q := by
  simp only [s.sum_eq,tr,Model.rates,Vacuum.form]
  nlinarith only [sq_nonneg (w s.g.v q+1),sq_nonneg (u s.g.v q),sq_nonneg (y s.g.v q),
    sq_nonneg (AreaWave.z s.g.v q),sq_nonneg (s.D q-1)]

theorem Collar.size (h : Collar s A k b c) (hz : k = s.theta (A,x)) :
    b ≤ 4/3 ∧ c ≤ 2*k := by
  have ht := h.early A (left_mem_Icc.mpr (le_add_of_nonneg_right h.length.le)) x
  let q := (A,x)
  have he : k*s.N q = s.sum q := by
    rw [hz,Model.theta]
    exact div_mul_cancel₀ _ (s.Npos q).ne'
  have hu : 3/4 < k*s.N q := (s.L q).trans_eq (he.trans (s.sum_eq _)).symm
  constructor
  · have ht' : k*b*s.N q ≤ 1 := ht.1
    linarith only [ht',mul_lt_mul_of_pos_left hu h.length]
  apply le_of_mul_le_mul_right _ (s.Npos q)
  rw [mul_assoc,he]
  exact ht.2.trans (twist_bound s q).le

theorem gain_limit (hk : 0 < k) (hc : 0 < c) (h : c ≤ 2*k) : gain k c ≤ 1 := by
  have hn := (div_le_iff₀ hk).mpr h
  have hh := pow_le_pow_left₀ (div_pos hc hk).le hn 2
  unfold gain
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [hh]⟩

theorem Collar.gap_eq (h : Collar s A k b c) (hz : k = s.theta (A,x)) :
    gap k b c = b*(√(4+(c/k)^2)-2)/2 := by
  obtain ⟨hb,hc⟩ := h.size hz
  have hk := (s.positive_expansion (A,x)).trans_eq hz.symm
  apply min_eq_right
  linarith only [hb,mul_le_mul_of_nonneg_left (gain_limit hk h.twist hc) h.length.le]

end
end Tidal.Focus
