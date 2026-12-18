import Tidal.Percentile.Ties

open Set
namespace Tidal.Percentile
noncomputable section
open scoped Classical

variable {I : Finset ℕ} {A X Y : ℕ → ℝ} {s w r d e u v : ℝ} {P : ℕ → Prop}

theorem Flat.interval (h : Flat I X r) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h₀ : u ≤ v) : rate I (fun i => X i ≤ v ∧ ¬ X i ≤ u) ≤ v-u+2*r := by
  have ha := split_rate I (fun i => X i ≤ v) (fun i => X i ≤ u)
  simp only [away,and_iff_right_of_imp (fun e : _ ≤ u => e.trans h₀)] at ha
  linarith only [ha,(abs_le.mp (h.closed hu)).1,(abs_le.mp (h.closed hv)).2]

private theorem nested (I : Finset ℕ) (h : ∀ i j, A i ≤ A j → P i → P j) :
    (∀ i, top I A s i → P i) ∨ (∀ i, P i → top I A s i) := by
  by_cases he : ∀ i, top I A s i → P i
  · exact .inl he
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  refine .inr fun j hj => ?_
  have h₀ : A i ≤ A j := le_of_not_ge fun e => hn (h _ _ e hj)
  exact (rate_mono (P := fun k => A j ≤ A k) (Q := fun k => A i ≤ A k)
    (I := I) (fun _ _ hk => h₀.trans hk)).trans hi

theorem top_near (hs : 0 ≤ s) (h : ∀ i j, A i ≤ A j → P i → P j)
    (ha : s-d ≤ rate I (top I A s)) (hp : |rate I P-s| ≤ e) :
    Within I (top I A s) P (d+e) := by
  have hu := top_upper I A hs
  have hb := balance I (top I A s) P
  have he := abs_le.mp hp
  have zero {R S : ℕ → Prop} (hl : ∀ i, R i → S i) : away I R S = 0 := by
    simp [away,rate,show ∀ i, ¬ (R i ∧ ¬ S i) from fun i h => h.2 (hl i h.1)]
  rcases nested I (s := s) h with hn|hn
  · constructor <;> linarith only [ha,hu,hb,he.1,he.2,zero hn]
  constructor <;> linarith only [ha,hu,hb,he.1,he.2,zero hn]

/-- A raw threshold lies between equidistant quantiles. At least
one of the two errors is confined to half of this interval. -/
theorem bracket (h : Flat I X r) (hu : u ∈ Icc (0:ℝ) s) (ht : s ≤ 1/2)
    (hd : 0 ≤ d) (ha : s-d ≤ rate I (top I A s)) {z : ℝ}
    (hl : ∀ i, X i ≤ u → z ≤ A i) (hh : ∀ i, z ≤ A i → X i ≤ 2*s-u) :
    Within I (top I A s) (fun i => X i ≤ s) (s-u+3*r+d) := by
  have hs := hu.1.trans hu.2
  have hv : s ∈ Icc (0:ℝ) 1 := ⟨hs,by linarith [ht]⟩
  have hr := (abs_nonneg _).trans (h 0)
  have hb := balance I (top I A s) (fun i => X i ≤ s)
  have hz := abs_le.mp (h.closed hv)
  have hm := top_upper I A hs
  rcases nested I (s := s) (A := A) (P := fun i => z ≤ A i) (fun _ _ h he => he.trans h) with hn|hn
  · have ht := h.interval hv (v := 2*s-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ (by linarith [hu.2])
    have he : away I (top I A s) (fun i => X i ≤ s) ≤ 2*s-u-s+2*r :=
      (rate_mono fun i _ hi => ⟨hh i (hn i hi.1),hi.2⟩).trans ht
    constructor <;> linarith only [ha,hd,hb,hz.2,he,hr]
  have ht := h.interval ⟨hu.1,hu.2.trans hv.2⟩ hv hu.2
  have he : away I (fun i => X i ≤ s) (top I A s) ≤ s-u+2*r :=
    (rate_mono fun i _ hi => ⟨hi.1,fun hu => hi.2 (hn i (hl i hu))⟩).trans ht
  constructor <;> linarith only [hd,hb,hz.1,hm,he,hr]

/-- The deliberate switch takes one interval from each side of the median. -/
def split (X : ℕ → ℝ) (u : ℝ) (i : ℕ) := X i ≤ u ∨ 1/2 ≤ X i ∧ X i ≤ 1-u

theorem split_count (I : Finset ℕ) (X : ℕ → ℝ) (P : ℕ → Prop) (hu : u < 1/2) :
    rate I (fun i => split X u i ∧ P i) =
      rate I (fun i => X i ≤ u ∧ P i) + rate I (fun i => X i ≤ 1-u ∧ P i) -
      rate I (fun i => X i < 1/2 ∧ P i) := by
  rw [rate_sum,rate_sum,rate_sum,rate_sum,← add_div,← sub_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine congrArg (· / (I.card:ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hl : X i < 1/2
  · simp [-one_div,split,hl,hl.not_ge,show X i ≤ 1-u by linarith]
  simp [-one_div,split,hl,not_lt.mp hl,show ¬X i ≤ u by linarith]

theorem Flat.split (h : Flat I X r) (hu : 0 ≤ u) (hv : u < 1/2) :
    |rate I (Percentile.split X u) - 1/2| ≤ 3*r := by
  have he := split_count I X (fun _ => True) hv
  simp only [and_true] at he
  have h₁ := abs_le.mp (h.closed (s := u) ⟨hu,by linarith⟩)
  have h₂ := abs_le.mp (h.closed (s := 1-u) ⟨by linarith,by linarith⟩)
  have h₃ := abs_le.mp (h.strict (s := 1/2) ⟨by norm_num,by norm_num⟩)
  rw [abs_le]
  constructor <;> linarith

theorem Fits.split (h : Fits w r I X Y) (hx : Flat I X r) (hu : 0 ≤ u) (hv : u < 1/2) :
    |rate I (fun i => Percentile.split X u i ∧ Y i ≤ 1/2) - ((1-w)*u+w/4)| ≤ 5*r := by
  have hm : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have h₁ := h u (1/2)
  have h₂ := h (1-u) (1/2)
  have h₃ := h (1/2) (1/2)
  simp only [law,cap_id hm,cap_id (show u ∈ Icc (0:ℝ) 1 from ⟨hu,by linarith⟩),
    cap_id (show 1-u ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩),
    min_eq_left hv.le,min_eq_right (show 1/2 ≤ 1-u by linarith),min_self,abs_le] at h₁ h₂ h₃
  have hc : rate I (fun i => X i < 1/2 ∧ Y i ≤ 1/2) ≤ joint I X Y (1/2) (1/2) :=
    rate_mono fun _ _ hi => ⟨hi.1.le,hi.2⟩
  have he : joint I X Y (1/2) (1/2) ≤ rate I (fun i => X i < 1/2 ∧ Y i ≤ 1/2) + 2*r := by
    refine (rate_cover ?_).trans (add_le_add le_rfl (hx.atom hm))
    exact fun _ _ h => h.1.lt_or_eq.imp (fun a => ⟨a,h.2⟩) id
  rw [split_count _ _ (fun i => Y i ≤ 1/2) hv,abs_le]
  unfold joint at *
  constructor <;> linarith

end
end Tidal.Percentile
