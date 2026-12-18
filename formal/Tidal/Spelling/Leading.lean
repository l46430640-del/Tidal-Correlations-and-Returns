import Tidal.Spelling.Strip

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Mixing Alternation

variable {u : ℕ → Bool} {x : ℝ} {k : ℕ}

theorem head_tail (hk : 0 < k) (h : x ∈ target u k) :
    bit x = u 0 ∧ gaussMap x ∈ target (fun i => u (i+1)) (k - if u 0 then 1 else 0) := by
  unfold target at h ⊢
  split at h
  · rename_i he
    generalize stop u k = n at h he
    cases n with
    | zero => simp [tally] at he; omega
    | succ n =>
      rw [Fresh.cons] at h
      refine ⟨h.1,?_⟩
      have hv : k = (if u 0 then 1 else 0)+tally (fun i => u (i+1)) n := by
        simp only [← he,tally,Finset.sum_range_succ',add_comm]
      have ht : k-(if u 0 then 1 else 0) = tally (fun i => u (i+1)) n := by omega
      obtain ⟨hi,hh,_⟩ := stopped ht.le
      rw [if_pos hh]
      exact fun i he => h.2 i (he.trans_le hi)
  exact False.elim h

theorem first_true (hk : 0 < k) (hu : u 0 = true) (h : x ∈ target u k) : x < median :=
  of_decide_eq_true ((head_tail hk h).1.trans hu)

theorem first_false (hk : 0 < k) (hu : u 0 = false) (h : x ∈ target u k) :
    median ≤ x ∧ gaussMap x ∈ target (fun i => u (i+1)) k := by
  obtain ⟨hb,he⟩ := head_tail hk h
  rw [hu,if_neg Bool.false_ne_true,Nat.sub_zero] at he
  exact ⟨le_of_not_gt (of_decide_eq_false (hb.trans hu)),he⟩

private theorem one_image {A : Set ℝ} (ha : MeasurableSet A) (j : ℕ) :
    phase.real (Mixing.branch j '' (A ∩ J)) / (2*log 2) =
      1/((j:ℝ)+1)^2 * score (1/(j+1)) A := by
  have hm : MeasurableSet (Mixing.branch j '' (A ∩ J)) :=
    (measurableEmbedding_gaussInv _).measurableSet_image.mpr (ha.inter measurableSet_Ioo)
  have ht := test (by simp [I] : (0:ℝ) ∈ I)
  rw [← Alternation.length hm,score,ht.conversion,one_branch ht ha,score,← integral_const_mul]
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hc : Measurable (fun x => 1/((j:ℝ)+1)^2 * kernel (1/(j+1)) x) := by
    unfold kernel
    fun_prop
  have hx := ae_restrict_of_ae (s := A) ae_gaussMeasure_mem_unit
  rw [integral_eq_lintegral_of_nonneg_ae (hx.mono fun x h => by
    have := h.1
    unfold kernel
    positivity) hc.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (hx.mono fun x h => ?_)
  dsimp only
  rw [transport (by simp [I] : (0:ℝ) ∈ I) (Ioo_subset_Icc_self h)]
  have := h.1
  unfold kernel
  congr 1
  field_simp
  ring

/-- A leading one allows the same estimate after each prescribed
inverse digit. Compare at its actual past, not at uniform measure. -/
theorem prepend_one (hk : 0 < k) (hu : u 0 = true) (j : ℕ) :
    phase (Mixing.branch j '' (target u k ∩ J)) ≤
      ENNReal.ofReal ((41/40/(((j:ℝ)+1)*(j+1+median)))*peak k) := by
  have hp := peak_pos k
  have hm := Fluctuation.mark.1
  unfold target
  split
  · rename_i he
    generalize stop u k = n at he ⊢
    cases n with
    | zero => simp [tally] at he; omega
    | succ n =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have ht : 1/((j:ℝ)+1) ∈ I := ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩
      have hh := best u n _ ht
      have hv : l = tally (fun i => u (i+1)) n := by
        simp only [tally,Finset.sum_range_succ',hu,if_true] at he
        exact (Nat.add_right_cancel he).symm
      rw [front,hu,if_pos rfl,← hv] at hh
      have hj := (normalized ht l).2
      rw [Alternation.length (stroke_meas _),stroke_eq,
        show phase.real (spell alternating (2*(l+1)-1)) = peak (l+1) from (exact_peak _).symm] at hj
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      change phase.real _ ≤ _
      rw [← div_le_div_iff_of_pos_right (by positivity : 0 < 2*log 2),
        one_image (Fresh.measurable_spell ..)]
      refine (mul_le_mul_of_nonneg_left (hh.trans ((le_div_iff₀' (by positivity)).mpr hj))
        (by positivity)).trans_eq ?_
      field_simp
  simp

theorem entry_digit (hx : Point x) (ha : median ≤ x) :
    1/x = 1+gaussMap x ∨ 1/x = 2+gaussMap x := by
  have hv : 1/x = digit x 0 + gaussMap x := hx.reciprocal 0
  have ht := one_div_le_one_div_of_le Fluctuation.mark.1 ha
  rw [Fluctuation.mark.2.2] at ht
  have hp : 0 < gaussMap x := (hx.iter 1).1.1
  have hh : 1 ≤ digit x 0 := by rw [← hx.nat_digit]; exact (digits x 0).pos
  have hb : digit x 0 < 3 := by
    have h : (digit x 0:ℝ) < 3 := by linarith [Fluctuation.mark.2.1]
    exact_mod_cast h
  rcases (show digit x 0 = 1 ∨ digit x 0 = 2 by omega) with h|h <;> simp [hv,h]

theorem first_branch (hx : Point x) (ha : median ≤ x) (ht : 1/2 < x) :
    1/x = 1+gaussMap x := by
  have hh : 0 < gaussMap x := (hx.iter 1).1.1
  exact (entry_digit hx ha).resolve_right
    (by linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) ht])

theorem double_zero (hk : 0 < k) (hu : u 0 = false) (hv : u 1 = false)
    (hx : Point x) (hm : x ≠ median) (h : x ∈ target u k) : 1/2 < x ∧ x ≤ 1/(1+median) := by
  obtain ⟨hl,hr⟩ := first_false hk hu h
  have hg : median ≤ gaussMap x := (first_false hk hv hr).1
  have hh : gaussMap x < 1 := (hx.iter 1).1.2
  have hs := one_div_lt_one_div_of_lt Fluctuation.mark.1 (hl.lt_of_ne hm.symm)
  rw [Fluctuation.mark.2.2] at hs
  have he := (entry_digit hx hl).resolve_right (by linarith only [hg,hs])
  rw [← one_div_one_div x,he]
  have hp := Fluctuation.mark.1
  exact ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

theorem bound_branch {d b : ℝ} (hb : 0 < b)
    (hv : ∀ t ∈ target u k ∩ J, b ≤ d+t) :
    phase (inverse false d '' (target u k ∩ J)) ≤ ENNReal.ofReal (1/b^2*peak k) := by
  refine (Measure.restrict_apply_le _ _).trans ((single_area false hb hv).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  simpa only [phase,Measure.restrict_apply' measurableSet_Ioo] using length u k

/-- Phase cost of an initial zero. The high part uses digit one,
the other digit two. Two zeros in a row leave only digit one. -/
theorem leading_zero (hk : 0 < k) (hu : u 0 = false) :
    phase (target u k) ≤ ENNReal.ofReal (947/1000*peak k) ∧
    phase (target u k ∩ Ioi (1/2)) ≤ ENNReal.ofReal (732/1000*peak k) ∧
    (u 1 = false → phase (target u k) ≤ ENNReal.ofReal (1/2*peak k)) := by
  let v (i : ℕ) := u (i+1)
  let A := Mixing.branch 0 '' (target v k ∩ J)
  let B := Mixing.branch 1 '' (target v k ∩ J)
  have hp := peak_pos k
  have ha (x) (hx : Point x) (h : x ∈ target u k) (ht : 1/2 < x) : x ∈ A := by
    obtain ⟨hl,hr⟩ := first_false hk hu h
    refine ⟨_,⟨hr,(hx.iter 1).1⟩,?_⟩
    norm_num [Mixing.branch,gaussInv,← first_branch hx hl ht]
  have he : phase (target u k ∩ Ioi (1/2)) ≤ phase A := by
    refine measure_mono_ae ?_
    filter_upwards [point_ae] with x hx h
    exact ha _ hx h.1 h.2
  cases hv : u 1 with
  | false =>
    have hh : phase (target u k) ≤ ENNReal.ofReal (1/2*peak k) := by
      refine le_trans (b := phase A) ?_ ?_
      · refine measure_mono_ae ?_
        have hn : ∀ᵐ x ∂phase, x ≠ median := ae_restrict_of_ae (by simp [ae_iff])
        filter_upwards [point_ae,hn] with x hx hn h
        exact ha _ hx h (double_zero hk hu hv hx hn h).1
      have ht := bound_branch (u := v) (d := 1)
        (show 0 < 1+median by linarith [Fluctuation.mark.1]) (fun x hx =>
          add_le_add_right (first_false hk hv hx.1).1 _)
      simp only [A,Mixing.branch,Nat.cast_zero,zero_add]
      refine ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp.le))
      unfold median
      rw [add_sub_cancel,Real.sq_sqrt (by norm_num)]
    exact ⟨hh.trans (ENNReal.ofReal_le_ofReal (by linarith)),(measure_mono inter_subset_left).trans (hh.trans
      (ENNReal.ofReal_le_ofReal (by linarith))),fun _ => hh⟩
  | true =>
    have ht : phase (target u k) ≤ phase (A ∪ B) := by
      refine measure_mono_ae ?_
      filter_upwards [point_ae] with x hx h
      obtain ⟨hl,hr⟩ := first_false hk hu h
      rcases entry_digit hx hl with hd|hd
      · left
        exact ⟨_,⟨hr,(hx.iter 1).1⟩,by norm_num [Mixing.branch,gaussInv,← hd]⟩
      right
      exact ⟨_,⟨hr,(hx.iter 1).1⟩,by norm_num [Mixing.branch,gaussInv,← hd]⟩
    have hi : phase A ≤ ENNReal.ofReal (732/1000*peak k) := by
      refine (prepend_one (u := v) hk hv 0).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp.le))
      rw [div_le_iff₀ (by have := Fluctuation.mark.1; positivity),Nat.cast_zero]
      linarith only [threshold.1.1]
    have hj : phase B ≤ ENNReal.ofReal (215/1000*peak k) := by
      refine (prepend_one (u := v) hk hv 1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp.le))
      rw [div_le_iff₀ (by have := Fluctuation.mark.1; positivity),Nat.cast_one]
      linarith only [threshold.1.1]
    refine ⟨ht.trans ((measure_union_le ..).trans ((add_le_add hi hj).trans_eq ?_)),
      he.trans hi,by simp⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end
end Tidal.Spelling
