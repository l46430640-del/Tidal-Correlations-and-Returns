import Tidal.Spelling.Cutoff

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Alternation (approx)
open Mixing (J)

variable {u : ℕ → Bool} {k : ℕ} {b : ℝ}

theorem top_edge (hk : 0 < k) (hu : u 0 = false) (hb : 3/4 ≤ b) (hb' : b < 1) :
    phase (target u k ∩ Ici b) ≤ ENNReal.ofReal (approx 4 (1/(1-b))*(59/20)*peak k) := by
  let V := target (fun i => u (i+1+1)) (k-1)
  have hp : 0 < 1-b := by linarith
  have hd : 2 ≤ 1/(1-b) := (le_div_iff₀ hp).mpr (by linarith)
  have hi : phase.real (target u k ∩ Ici b) ≤ approx 4 (1/(1-b)) * phase.real V := by
    apply strip_bound true hd
    rintro x hx ⟨ht,hh⟩
    have hl : b ≤ x := hh
    obtain ⟨hl',hs⟩ := first_false hk hu ht
    have he := first_branch hx hl' (by linarith)
    have hh' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3/4) (hb.trans hl)
    have hg : gaussMap x < median := by linarith [threshold.1.1]
    obtain ⟨ha,hr⟩ := head_tail hk hs
    rw [← ha,show bit (gaussMap x) = true from decide_eq_true hg,if_pos rfl] at hr
    have hv : 1/gaussMap x = digit x 1 + gaussMap (gaussMap x) := hx.reciprocal 1
    have hh : 0 < gaussMap x := (hx.iter 1).1.1
    have heq : 1/(1-x) = (↑(digit x 1+1):ℝ) + gaussMap (gaussMap x) := by
      rw [Nat.cast_add,Nat.cast_one,add_right_comm,← hv]
      conv_lhs => rw [← one_div_one_div x,he]
      rw [show 1-1/(1+gaussMap x) = gaussMap x/(1+gaussMap x) by field_simp; ring]
      field_simp
    refine ⟨_,⟨hr,(hx.iter 2).1⟩,digit x 1+1,?_,?_⟩
    · rw [← heq]
      exact one_div_le_one_div_of_le (sub_pos.mpr hx.1.2) (by linarith)
    rw [inverse,if_pos rfl,add_zero,← heq,one_div_one_div,sub_sub_cancel]
  have ht : phase.real V ≤ peak (k-1) :=
    ENNReal.toReal_le_of_le_ofReal (peak_pos _).le (length ..)
  have hv := (next_peak (k-1)).2
  rw [Nat.sub_add_cancel hk] at hv
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),mul_assoc]
  have : 0 ≤ 2*(1/(1-b))-1 := by linarith
  exact ENNReal.ofReal_le_ofReal (hi.trans (mul_le_mul_of_nonneg_left (ht.trans hv)
    (by unfold approx; positivity)))

theorem bottom_edge (hk : 0 < k) (hu : u 0 = false) :
    phase (target u k ∩ Iic (1/2)) ≤ ENNReal.ofReal (1/4*peak k) := by
  let v (i : ℕ) := u (i+1)
  have hh : phase (target u k ∩ Iic (1/2)) ≤
      phase (inverse false 2 '' (target v k ∩ J)) := by
    refine measure_mono_ae ?_
    filter_upwards [point_ae] with x hx h
    obtain ⟨hl,hr⟩ := first_false hk hu h.1
    have ht := one_div_le_one_div_of_le hx.1.1 h.2
    have hg : gaussMap x < 1 := (hx.iter 1).1.2
    have he := (entry_digit hx hl).resolve_left (by linarith only [ht,hg])
    exact ⟨_,⟨hr,(hx.iter 1).1⟩,by simp [inverse,← he]⟩
  refine hh.trans ((bound_branch (by norm_num : (0:ℝ) < 2)
    (fun t ht => le_add_of_nonneg_right ht.2.1.le)).trans_eq ?_)
  norm_num

theorem middle_edge (hk : 0 < k) (hu : u 0 = false) :
    phase (target u k ∩ Iic (2/3)) ≤ ENNReal.ofReal (1/2*peak k) ∧
    phase (target u k ∩ Iic (4/5)) ≤ ENNReal.ofReal (13/20*peak k) := by
  let v (i : ℕ) := u (i+1)
  have hp := peak_pos k
  cases hv : u 1 with
  | false =>
    have hs := (leading_zero hk hu).2.2 hv
    exact ⟨(measure_mono inter_subset_left).trans hs,(measure_mono inter_subset_left).trans
      (hs.trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩
  | true =>
    constructor
    · refine le_trans (b := phase (target u k ∩ Iic (1/2))) (measure_mono_ae ?_)
        ((bottom_edge hk hu).trans (ENNReal.ofReal_le_ofReal (by linarith)))
      filter_upwards [point_ae] with x hx h
      obtain ⟨hl,hr⟩ := first_false hk hu h.1
      refine ⟨h.1,show x ≤ 1/2 from le_of_not_gt (fun he => ?_)⟩
      have hh := first_branch hx hl he
      have ht := one_div_le_one_div_of_le hx.1.1 h.2
      linarith only [hh,ht,first_true hk hv hr,threshold.1.2]
    let A := target v k ∩ Ici ((1:ℝ)/4)
    let B := inverse false 1 '' (A ∩ J)
    have ht : phase (target u k ∩ Iic (4/5)) ≤ phase ((target u k ∩ Iic (1/2)) ∪ B) := by
      refine measure_mono_ae ?_
      filter_upwards [point_ae] with x hx h
      rcases le_or_gt x (1/2) with he|he
      · exact .inl ⟨h.1,he⟩
      obtain ⟨hl,hr⟩ := first_false hk hu h.1
      have hh := first_branch hx hl he
      have hs := one_div_le_one_div_of_le hx.1.1 h.2
      exact .inr ⟨_,⟨⟨hr,show 1/4 ≤ gaussMap x by linarith⟩,(hx.iter 1).1⟩,
        by simp [inverse,← hh]⟩
    have hm : volume (A ∩ J) ≤ ENNReal.ofReal (5/8*peak k) := by
      have h := clipped (u := v) (r := 5/8) hk hv (by norm_num : 3 ≤ 4)
        (by constructor <;> norm_num) (by norm_num)
      simpa only [phase,Measure.restrict_apply' measurableSet_Ioo,Nat.cast_ofNat] using h
    have hb : phase B ≤ ENNReal.ofReal (2/5*peak k) := by
      refine (Measure.restrict_apply_le _ _).trans ((single_area false
        (by norm_num : (0:ℝ) < 5/4) ?_).trans ((mul_le_mul_right hm _).trans_eq ?_))
      · rintro t ⟨⟨_,hh⟩,_⟩
        change 1/4 ≤ t at hh
        linarith
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    refine ht.trans ((measure_union_le ..).trans ((add_le_add (bottom_edge hk hu) hb).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end
end Tidal.Spelling
