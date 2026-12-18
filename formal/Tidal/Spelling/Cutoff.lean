import Tidal.Spelling.Leading
import Tidal.Spelling.Window

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Alternation (squares approx)

variable {u : ℕ → Bool} {k m : ℕ} {b : ℝ}

theorem strip_bound {A V : Set ℝ} (a : Bool) (hb : 2 ≤ b)
    (hs : ∀ x, Point x → x ∈ A → x ∈ strip a 0 b V) :
    phase.real A ≤ approx 4 b * phase.real V := by
  have he : phase A ≤ volume (strip a 0 b V) := by
    refine le_trans (b := phase (strip a 0 b V)) (measure_mono_ae ?_)
      (Measure.restrict_apply_le _ _)
    filter_upwards [point_ae] with x hx h
    exact hs _ hx h
  have hv := strip_size a V le_rfl (le_trans (by norm_num) hb)
  rw [add_zero] at hv
  have hh := he.trans (hv.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (Alternation.bounds hb).2) _))
  have hp : 0 ≤ approx 4 b := by
    have : 0 ≤ 2*b-1 := by linarith
    unfold approx
    positivity
  have ht := ENNReal.toReal_mono (by finiteness) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at ht

theorem after_one (hk : 0 < k) (hu : u 0 = true) (hb : 2 ≤ b) :
    phase (target u k ∩ Iic (1/b)) ≤ ENNReal.ofReal (approx 4 b*(59/20)*peak k) := by
  let V := target (fun i => u (i+1)) (k-1)
  have hi : phase.real (target u k ∩ Iic (1/b)) ≤ approx 4 b * phase.real V := by
    apply strip_bound false hb
    rintro x hx ⟨ht,hh⟩
    have hr := (head_tail hk ht).2
    rw [hu,if_pos rfl] at hr
    have he : 1/x = digit x 0 + gaussMap x := hx.reciprocal 0
    have ha := one_div_le_one_div_of_le hx.1.1 hh
    rw [he,one_div_one_div] at ha
    exact ⟨_,⟨hr,(hx.iter 1).1⟩,_,ha,by simp [inverse,← he]⟩
  have ht : phase.real V ≤ peak (k-1) :=
    ENNReal.toReal_le_of_le_ofReal (peak_pos _).le (length ..)
  have hv := (next_peak (k-1)).2
  rw [Nat.sub_add_cancel hk] at hv
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),mul_assoc]
  have : 0 ≤ 2*b-1 := by linarith
  exact ENNReal.ofReal_le_ofReal (hi.trans (mul_le_mul_of_nonneg_left (ht.trans hv)
    (by unfold approx; positivity)))

/-- Starting above the cutoff omits whole inverse digits, with the
same suffix as the word that remains. Compare both with that suffix. -/
theorem clipped {r : ℝ} (hk : 0 < k) (hu : u 0 = true) (hm : 3 ≤ m)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hc : (1-r)*(13/25) ≤ 1/((m:ℝ)+1)-1/(m+10000+1)) :
    phase (target u k ∩ Ici (1/(m:ℝ))) ≤ ENNReal.ofReal (r*peak k) := by
  have h : phase.real (target u k ∩ Ici (1/(m:ℝ))) ≤ r*phase.real (target u k) := by
    unfold target
    split
    · rename_i he
      generalize stop u k = n at he ⊢
      cases n with
      | zero => simp [tally] at he; omega
      | succ n =>
        let V := spell (fun i => u (i+1)) n
        let U := spell u (n+1)
        have hv : MeasurableSet V := Fresh.measurable_spell ..
        have hd : (3:ℝ) ≤ m := by exact_mod_cast hm
        have hm' : 1/(m:ℝ) < median :=
          (one_div_le_one_div_of_le (by norm_num) hd).trans_lt (by linarith [threshold.1.1])
        have hl : phase.real U ≤ 13/25*phase.real V := by
          refine (strip_bound (V := V) false (show (2:ℝ) ≤ 12/5 by norm_num) ?_).trans
            (mul_le_mul_of_nonneg_right (by norm_num [approx]) measureReal_nonneg)
          intro x hx h
          rw [show U = spell u (n+1) from rfl,Fresh.cons] at h
          have hg : x < median := of_decide_eq_true (h.1.trans hu)
          have he : 1/x = digit x 0 + gaussMap x := hx.reciprocal 0
          have hi := one_div_lt_one_div_of_lt hx.1.1 hg
          rw [Fluctuation.mark.2.2,he] at hi
          exact ⟨_,⟨h.2,(hx.iter 1).1⟩,digit x 0,by linarith [threshold.1.1],
            by simp [inverse,← he]⟩
        have hd' : Disjoint (U ∩ Ici (1/(m:ℝ))) (window m 10000 V) :=
          disjoint_left.mpr fun _ h h' => (h.2 : 1/(m:ℝ) ≤ _).not_gt h'.1.2
        have hsub : (U ∩ Ici (1/(m:ℝ))) ∪ window m 10000 V ⊆ U := by
          refine union_subset inter_subset_left (fun x hx => ?_)
          rw [show U = spell u (n+1) from rfl,Fresh.cons]
          exact ⟨(decide_eq_true (hx.1.2.trans hm')).trans hu.symm,hx.2⟩
        have ht := measureReal_mono (μ := phase) hsub
        rw [measureReal_union hd' (measurableSet_Ioo.inter (measurable_gaussMap hv))] at ht
        have hh := window_size (show 1 ≤ m by omega) 10000 hv
        push_cast at hh
        change phase.real (U ∩ _) ≤ r*phase.real U
        linarith only [ht,hh,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr.2),
          mul_le_mul_of_nonneg_right hc (measureReal_nonneg (μ := phase) (s := V))]
    simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (peak_pos _).le (length u k)) hr.1))

end
end Tidal.Spelling
