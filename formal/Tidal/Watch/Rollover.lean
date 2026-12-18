import Tidal.Watch.Readout

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y z r ε : ℝ} {i j n : ℕ}

private theorem lift (hx : x ∈ input r ε) (hy : y ∈ input r ε)
    (ha : n ≤ common digit r ε) (hz : Point z)
    (hxz : gaussMap^[n] x < z) (hzy : z < gaussMap^[n] y) :
    ∃ w ∈ input r ε, gaussMap^[n] w = z := by
  have hh : Agree n x y := by
    intro i hi
    apply PNat.eq
    rw [hx.1.nat_digit,hy.1.nat_digit]
    exact correct hx hy (hi.trans_le ha)
  have hq : branch x n (gaussMap^[n] y) = y := by
    change gaussWord (word x n).val _ = _
    rw [same_word.mp hh,hy.1.prefix]
  have hirr (w : List ℕ) : Irrational (gaussWord w z) := by
    induction w with
    | nil => exact hz.2
    | cons a w ih =>
      change Irrational (1/((a:ℝ)+gaussWord w z))
      rw [one_div]
      exact (ih.natCast_add a).inv
  refine ⟨branch x n z,⟨⟨gaussWord_mem_open_unit _ (digitPrefix_positive _ _) hz.1,
    hirr _⟩,?_⟩,?_⟩
  · have hl := (mul_pos (half_pos (len_pos x n)) (sub_pos.mpr hxz)).trans_le
      (secant x n (hx.1.iter n).1.1.le hz.1.2.le hxz)
    have hr := (mul_pos (half_pos (len_pos x n)) (sub_pos.mpr hzy)).trans_le
      (secant x n hz.1.1.le (hy.1.iter n).1.2.le hzy)
    rw [show branch x n (gaussMap^[n] x) = x from hx.1.prefix n] at hl
    rw [hq] at hr
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx.2
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy.2
    rcases neg_one_pow_eq_or ℝ n with h|h <;> rw [h] at hl hr <;>
      rw [abs_le] <;> constructor <;> linarith
  have he := cancel_word (digitPrefix (digits x) n) (digitPrefix_positive _ _) hz.1
  rwa [digitPrefix_length] at he

private theorem insert_tail (hx : x ∈ input r ε) (hy : y ∈ input r ε)
    (ha : n ≤ common digit r ε) {m : ℕ} (hm : 1 ≤ m) (hz : Point z)
    (hxz : m+z < digit x n + gaussMap^[n+1] x)
    (hzy : digit y n + gaussMap^[n+1] y < m+z) :
    ∃ w ∈ input r ε, gaussMap^[n+1] w = z := by
  have hp : 0 < (m:ℝ)+z := add_pos_of_nonneg_of_pos (by positivity) hz.1.1
  have hd : 1/((m:ℝ)+z) = gaussWord [m] z := rfl
  have hu : Point (1/((m:ℝ)+z)) := by
    rw [hd]
    refine ⟨gaussWord_mem_open_unit _ (by simpa) hz.1,?_⟩
    rw [← hd,one_div]
    exact (hz.2.natCast_add m).inv
  rw [← hx.1.reciprocal] at hxz
  rw [← hy.1.reciprocal] at hzy
  obtain ⟨w,hw,he⟩ := lift hx hy ha hu
    ((lt_div_iff₀ hp).mpr (by linarith only [((lt_div_iff₀ (hx.1.iter n).1.1).mp hxz)]))
    ((div_lt_iff₀ hp).mpr (by linarith only [((div_lt_iff₀ (hy.1.iter n).1.1).mp hzy)]))
  refine ⟨w,hw,?_⟩
  rw [Function.iterate_succ_apply',he,hd]
  exact cancel_word [m] (by simpa) hz.1

theorem median_reciprocal : 0 < median ∧ median < 1 ∧ 1/median = 2+median := by
  unfold median
  have h := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp := sqrt_nonneg (2:ℝ)
  have h₀ : 0 < √2-1 := by nlinarith
  refine ⟨h₀,by nlinarith,(div_eq_iff h₀.ne').mpr ?_⟩
  nlinarith

private theorem split_digits (hx : x ∈ input r ε) (hy : y ∈ input r ε)
    (ha : n ≤ common digit r ε) (hd : digit y n < digit x n) :
    n ∈ disputed future r ε := by
  have hp (v : ℝ) (hv : Point v) : 1 ≤ digit v n := by
    rw [← hv.nat_digit]
    exact (digits v n).pos
  have h₁ := (hx.1.iter (n+1)).1
  have h₂ := (hy.1.iter (n+1)).1
  obtain ⟨u,hi,hu,hu'⟩ := exists_irrational_btwn (lt_min median_reciprocal.1 h₁.1)
  obtain ⟨v,hj,hv,hv'⟩ := exists_irrational_btwn (max_lt median_reciprocal.2.1 h₂.2)
  obtain ⟨hl,hu'⟩ := lt_min_iff.mp hu'
  obtain ⟨hr,hv⟩ := max_lt_iff.mp hv
  have hD : (digit y n:ℝ)+1 ≤ digit x n := by exact_mod_cast hd
  obtain ⟨a,ha',hea⟩ := insert_tail hx hy ha (hp x hx.1)
    ⟨⟨hu,hu'.trans h₁.2⟩,hi⟩ (by linarith only [hu']) (by linarith only [hD,h₂.2,hu])
  obtain ⟨b,hb',heb⟩ := insert_tail hx hy ha (hp y hy.1)
    ⟨⟨h₂.1.trans hv,hv'⟩,hj⟩ (by linarith only [hD,h₁.1,hv']) (by linarith only [hv])
  refine ⟨a,ha',b,hb',?_⟩
  simp only [future,hea,heb,bit,decide_eq_true hl,decide_eq_false hr.not_gt]
  decide

/-- At a disputed digit the reciprocal interval straddles an integer.
The next tail can be arbitrarily close to either endpoint. -/
theorem rollover (h : (disputed digit r ε).Nonempty) :
    common digit r ε ∈ disputed future r ε := by
  obtain ⟨x,hx,y,hy,hh⟩ := Nat.sInf_mem h
  rcases lt_or_gt_of_ne hh with he|he
  · exact split_digits hy hx le_rfl he
  exact split_digits hx hy le_rfl he

private theorem unique_input (h : ¬(disputed digit r ε).Nonempty)
    (hx : x ∈ input r ε) (hy : y ∈ input r ε) : x = y := by
  have hh : digits x = digits y := by
    funext j
    apply PNat.eq
    rw [hx.1.nat_digit,hy.1.nat_digit]
    exact by_contra fun hv => h ⟨j,x,hx,y,hy,hv⟩
  exact hx.1.code.symm.trans ((congrArg gaussCode hh).trans hy.1.code)

/-- Nondegenerate intervals always have an actual first dispute
in each alphabet, even if the true phase is an endpoint. -/
theorem finite (hx : x ∈ input r ε) (he : 0 < ε) :
    common digit r ε ∈ disputed digit r ε ∧ common future r ε ∈ disputed future r ε := by
  have h : (disputed digit r ε).Nonempty := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx.2
    rcases le_total x r with hl|hl
    · obtain ⟨y,hy,hy',hu⟩ := exists_irrational_btwn
        (lt_min hx.1.1.2 (show x < r+2*ε by linarith))
      obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
      exact hy'.ne (unique_input hn hx (y := y)
        ⟨⟨⟨hx.1.1.1.trans hy',ha⟩,hy⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    obtain ⟨y,hy,hu,hy'⟩ := exists_irrational_btwn
      (max_lt hx.1.1.1 (show r-2*ε < x by linarith))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hu
    exact hy'.ne (unique_input hn (x := y)
      ⟨⟨⟨ha,hy'.trans hx.1.1.2⟩,hy⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩ hx)
  exact ⟨Nat.sInf_mem h,Nat.sInf_mem ⟨_,rollover h⟩⟩

/-- The binary forecast cannot last longer than the integer forecast.
No typicality, accuracy or late-time assumption is needed. -/
theorem shorter (r ε : ℝ) : common future r ε ≤ common digit r ε := by
  by_cases h : (disputed digit r ε).Nonempty
  · exact Nat.sInf_le (rollover h)
  have he : disputed future r ε = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨x,hx,y,hy,hs⟩
    exact hs (congrArg (fun z => future z i) (unique_input h hx hy))
  rw [common,he,Nat.sInf_empty]
  exact Nat.zero_le _

end
end Tidal.Watch
