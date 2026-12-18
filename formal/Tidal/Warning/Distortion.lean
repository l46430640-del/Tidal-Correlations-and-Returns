import Tidal.Warning.Zone

open Set Filter Topology Real MeasureTheory
namespace Tidal.Warning
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Cluster
open Scale (D D_pos prefix_difference)

variable {x y d σ u v : ℝ} {n : ℕ} {C : Set ℝ}

/-- The digit before the split controls the distortion over its whole cylinder. -/
def Flat (x : ℝ) (n : ℕ) (d : ℝ) :=
  (gaussDenoms (digits x) n).2 ≤ d*Q x n

theorem flat (hx : Point x) (hd : 0 < d) (hh : 1/d ≤ digit x (n-1)) : Flat x n d := by
  cases n with
  | zero =>
    change (0:ℝ) ≤ d*Q x 0
    exact mul_nonneg hd.le (Q_pos ..).le
  | succ n =>
    change Q x n ≤ d*Q x (n+1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (advance hx n).1 hd.le)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Q_pos ..).le ((div_le_iff₀' hd).mp hh)

theorem small (hx : Point x) (hd : 0 < d) (hh : 1/d ≤ digit x n) :
    gaussMap^[n] x ≤ d := by
  have ht := (mul_le_mul_of_nonneg_right hh (hx.iter n).1.1.le).trans (bound hx n).1.le
  rwa [one_div,inv_mul_le_iff₀ hd,mul_one] at ht

private theorem upperD (h : Flat x n d) (hu : u ∈ Ioo (0:ℝ) 1) :
    D x n u ≤ (1+d)*Q x n := by
  change Q x n + (gaussDenoms (digits x) n).2*u ≤ _
  rw [add_mul,one_mul]
  exact add_le_add_right ((mul_le_of_le_one_right
    (gaussDenoms_bounds (digits x) n).2.1 hu.2.le).trans h) _

theorem flat_distance (hd : 0 < d) (h : Flat x n d)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    (1+d)⁻¹^2*mesh x n*|u-v| ≤ |branch x n u-branch x n v| := by
  have he := congrArg abs (prefix_difference x n hv.1.le hu.1.le)
  have h₁ := D_pos x n hu.1.le
  have h₂ := D_pos x n hv.1.le
  have hq := Q_pos x n
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,abs_of_pos (mul_pos h₂ h₁)] at he
  rw [he,div_eq_inv_mul |u-v|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh := mul_le_mul (upperD h hv) (upperD h hu) h₁.le (by positivity)
  refine le_trans ?_ (one_div_le_one_div_of_le (mul_pos h₂ h₁) hh |>.trans_eq (one_div _))
  rw [mesh,one_div,← sq,mul_pow,one_div,mul_inv,inv_pow]

theorem flat_fan (hd : 0 < d) (h : Flat x n d) (hc : C ⊆ Ioo (0:ℝ) 1) :
    ENNReal.ofReal ((1+d)⁻¹^2*mesh x n*phase.real C) ≤ volume (fan x n C) := by
  have hp := positive x n
  have hm : branch x n '' C ⊆ cyl x n := image_mono hc
  have hv : volume (branch x n '' C) = phase (branch x n '' C) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr (hm.trans (cyl_sub _))]
  rw [ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    phase,Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr hc]
  refine (Section.length_lower (S := C) (by positivity)
    (fun _ ha _ hb => flat_distance hd h (hc ha) (hc hb))).trans ?_
  rw [hv]
  refine (measure_mono_ae (t := fan x n C) ?_).trans (Measure.restrict_apply_le ..)
  filter_upwards [point_ae] with y hy he
  refine ⟨hy,(matchAt hy).mp (hm he),?_⟩
  obtain ⟨t,ht,rfl⟩ := he
  have he := cancel_word (word x n).val (word x n).property.2 (hc ht)
  rw [(word x n).property.1] at he
  change gaussMap^[n] (branch x n t) = t at he
  rw [he]
  exact ht

theorem bounds (hs : Streak.Sign σ) (hσ : Streak.side σ n = 1)
    (hd : 0 < d) (hx : Point x) (hv : gaussMap^[n] x ≤ d)
    (hc : C ⊆ Ioo (2*65536*d) (1/3)) (hy : y ∈ fan x n C) :
    σ*(y-x) = |y-x| ∧ |y-x| ∈ Ioo (6*d*mesh x n) (mesh x n/3) := by
  obtain ⟨hp,ha,hh⟩ := hy
  have hl := (hc hh).1
  have hu := (hc hh).2
  have he : 0 ≤ σ*(y-x) := by
    by_contra! h
    have hr := Streak.monotone hp hx ha.symm hs (by linarith only [h])
    rw [hσ] at hr
    linarith
  have ht : |gaussMap^[n] x-gaussMap^[n] y| ∈ Ioo (24*d) (1/3) :=
    ⟨by linarith [neg_le_abs (gaussMap^[n] x-gaussMap^[n] y)],
     abs_lt.mpr ⟨by linarith [(hx.iter n).1.1],by linarith⟩⟩
  refine ⟨?_,?_⟩
  · rw [← abs_of_nonneg he,abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  rw [abs_sub_comm,mesh,mul_one_div,div_div]
  have hq := sq_pos_of_pos (Q_pos x n)
  rw [mem_Ioo,div_lt_iff₀ hq,lt_div_iff₀ (by positivity)]
  constructor <;> linarith only [ht.1,ht.2,(gain hx hp ha).1,(gain hx hp ha).2]


end
end Tidal.Warning
