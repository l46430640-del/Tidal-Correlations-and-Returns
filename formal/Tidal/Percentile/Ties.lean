import Tidal.Percentile.Position

open Set
namespace Tidal.Percentile
noncomputable section
open scoped Classical

/-! Empirical rates. Ranking ties last can leave a deficit at a
quantile, but at most the mass of one level set. -/

variable {I : Finset ℕ} {P Q R S : ℕ → Prop} {X Y : ℕ → ℝ} {w r s u v d e : ℝ}

theorem rate_mono (h : ∀ i ∈ I, P i → Q i) : rate I P ≤ rate I Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.monotone_filter_right _ h))) (Nat.cast_nonneg _)

theorem rate_eq (h : ∀ i ∈ I, P i ↔ Q i) : rate I P = rate I Q := by
  rw [rate,rate,Finset.filter_congr h]

theorem rate_cover (h : ∀ i ∈ I, P i → Q i ∨ R i) :
    rate I P ≤ rate I Q + rate I R := by
  rw [rate,rate,rate,← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_union.mpr ((h i hi hp).imp
    (fun e => Finset.mem_filter.mpr ⟨hi,e⟩) (fun e => Finset.mem_filter.mpr ⟨hi,e⟩))

def away (I : Finset ℕ) (P Q : ℕ → Prop) := rate I fun i => P i ∧ ¬ Q i

theorem split_rate (I : Finset ℕ) (P Q : ℕ → Prop) :
    rate I P = away I P Q + rate I (fun i => P i ∧ Q i) := by
  rw [away,rate_sum,rate_sum,rate_sum,← add_div,← Finset.sum_add_distrib]
  apply congrArg (· / (I.card:ℝ))
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases p : P i <;> by_cases q : Q i <;> simp [p,q]

theorem balance (I : Finset ℕ) (P Q : ℕ → Prop) :
    away I P Q - away I Q P = rate I P - rate I Q := by
  rw [split_rate I P Q,split_rate I Q P,rate_eq (P := fun i => P i ∧ Q i)
    (Q := fun i => Q i ∧ P i) (I := I) (fun _ _ => and_comm)]
  ring

def Within (I : Finset ℕ) (P Q : ℕ → Prop) (d : ℝ) :=
  away I P Q ≤ d ∧ away I Q P ≤ d

theorem Within.inter (h : Within I P Q d) (h' : Within I R S e) :
    |rate I (fun i => P i ∧ R i) - rate I (fun i => Q i ∧ S i)| ≤ d + e := by
  have aux {P Q R S : ℕ → Prop} (ha : away I P Q ≤ d) (hb : away I R S ≤ e) :
      rate I (fun i => P i ∧ R i) ≤ d + e + rate I (fun i => Q i ∧ S i) := by
    rw [split_rate I (fun i => P i ∧ R i) (fun i => Q i ∧ S i)]
    refine add_le_add ((rate_cover ?_).trans (add_le_add ha hb)) (rate_mono fun _ _ h => h.2)
    intro i _ h
    by_cases hc : Q i
    · exact .inr ⟨h.1.2,fun hs => h.2 ⟨hc,hs⟩⟩
    exact .inl ⟨h.1.1,hc⟩
  rw [abs_le]
  constructor <;> linarith only [aux h.1 h'.1,aux h.2 h'.2]

def Flat (I : Finset ℕ) (X : ℕ → ℝ) (r : ℝ) :=
  ∀ s, |rate I (fun i => X i ≤ s)-cap s| ≤ r

theorem Fits.flat (h : Fits w r I X Y) (hx : ∀ i, X i ≤ 1) (hy : ∀ i, Y i ≤ 1) :
    Flat I X r ∧ Flat I Y r := by
  constructor
  · intro s
    simpa only [joint,hy,and_true,left] using h s 1
  intro s
  simpa only [joint,hx,true_and,right] using h 1 s

theorem Flat.closed (h : Flat I X r) (hs : s ∈ Icc (0:ℝ) 1) :
    |rate I (fun i => X i ≤ s)-s| ≤ r := by simpa only [cap_id hs] using h s

theorem Flat.strict (h : Flat I X r) (hs : s ∈ Icc (0:ℝ) 1) :
    |rate I (fun i => X i < s)-s| ≤ r := by
  have hr := (abs_nonneg _).trans (h s)
  rw [abs_le]
  constructor
  · by_contra! ht
    obtain ⟨u,hu,hu'⟩ := exists_between (by linarith : rate I (fun i => X i < s)+r < s)
    have h₀ := ((rate_unit I (fun i => X i < s)).1.trans (le_add_of_nonneg_right hr)).trans hu.le
    have hm : rate I (fun i => X i ≤ u) ≤ rate I (fun i => X i < s) :=
      rate_mono fun _ _ hi => hi.trans_lt hu'
    linarith only [hu,hm,(abs_le.mp (h.closed ⟨h₀,hu'.le.trans hs.2⟩)).1]
  have hm : rate I (fun i => X i < s) ≤ rate I (fun i => X i ≤ s) :=
    rate_mono fun _ _ hi => hi.le
  linarith only [hm,(abs_le.mp (h.closed hs)).2]

theorem Flat.atom (h : Flat I X r) (hs : s ∈ Icc (0:ℝ) 1) :
    rate I (fun i => X i = s) ≤ 2*r := by
  have ht := split_rate I (fun i => X i ≤ s) (fun i => X i < s)
  simp only [away,not_lt,← le_antisymm_iff,
    and_iff_right_of_imp (fun e : _ < s => e.le)] at ht
  linarith only [ht,(abs_le.mp (h.closed hs)).2,(abs_le.mp (h.strict hs)).1]

def top (I : Finset ℕ) (A : ℕ → ℝ) (s : ℝ) (i : ℕ) := position I A i ≤ s

theorem top_upper (I : Finset ℕ) (A : ℕ → ℝ) (hs : 0 ≤ s) : rate I (top I A s) ≤ s := by
  by_cases h : (I.filter (top I A s)).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image _ A h
    exact (rate_mono (fun j hj h => hm j (Finset.mem_filter.mpr ⟨hj,h⟩))).trans
      (show position I A i ≤ s from (Finset.mem_filter.mp hi).2)
  rw [rate,Finset.not_nonempty_iff_eq_empty.mp h]
  simpa using hs

theorem top_lower (A : ℕ → ℝ) (hs : s ≤ 1) (hd : 0 ≤ d) (hr : ∀ s, rate I (fun i => A i = s) ≤ d)
    (hi : I.Nonempty) : s-d ≤ rate I (top I A s) := by
  by_cases h : (I.filter fun i => ¬ top I A s i).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ A h
    have he : rate I (fun j => A i ≤ A j) ≤ rate I (top I A s) + rate I (fun j => A j = A i) := by
      refine rate_cover ?_
      intro j hj he
      exact or_iff_not_imp_left.mpr fun hn => (hm j (Finset.mem_filter.mpr ⟨hj,hn⟩)).antisymm he
    have hu : s < rate I (fun j => A i ≤ A j) :=
      not_le.mp (show ¬position I A i ≤ s from (Finset.mem_filter.mp hi).2)
    linarith only [hu,he,hr (A i)]
  have hh : I.filter (top I A s) = I := Finset.filter_true_of_mem fun i hi =>
    Classical.byContradiction fun hn => h ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  rw [rate,hh,div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hi).ne')]
  linarith

end
end Tidal.Percentile
