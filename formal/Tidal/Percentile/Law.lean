import Tidal.Ranks.Uniform

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open scoped Classical

/-! The common part has distribution min(s,t), the separated part s*t.
Extend both distribution functions to all real thresholds. -/

def cap (u : ℝ) := max 0 (min 1 u)

def law (w s t : ℝ) := (1-w)*min (cap s) (cap t) + w*(cap s*cap t)

variable {s t u v w d : ℝ}

theorem unit (s : ℝ) : cap s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem cap_id (hs : s ∈ Icc (0:ℝ) 1) : cap s = s := by
  rw [cap,min_eq_right hs.2,max_eq_right hs.1]

theorem left (w s : ℝ) : law w s 1 = cap s := by
  rw [law,cap_id (right_mem_Icc.mpr zero_le_one),min_eq_left (unit _).2]
  ring

theorem right (w s : ℝ) : law w 1 s = cap s := by
  rw [law,cap_id (right_mem_Icc.mpr zero_le_one),min_eq_right (unit _).2]
  ring

theorem cap_step (hd : 0 ≤ d) (hs : s ≤ u+d) : cap s ≤ cap u+d := by
  apply max_le (add_nonneg (unit u).1 hd)
  by_cases hu : 1 ≤ u
  · rw [cap,min_eq_left hu,max_eq_right zero_le_one]
    exact (min_le_left ..).trans (le_add_of_nonneg_right hd)
  have h : u ≤ cap u := by rw [cap,min_eq_right (le_of_not_ge hu)]; exact le_max_right ..
  exact (min_le_right ..).trans (hs.trans (by gcongr))

theorem law_step (hw : w ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (hs : s ≤ u+d) (ht : t ≤ v+d) : law w s t ≤ law w u v + 2*d := by
  have ha := cap_step hd hs
  have hb := cap_step hd ht
  have hm : min (cap s) (cap t) ≤ min (cap u) (cap v)+d := by
    rw [← min_add_add_right]; exact min_le_min ha hb
  have hp : cap s * cap t ≤ cap u * cap v + 2*d := by
    linarith only [mul_le_mul_of_nonneg_right ha (unit t).1,
      mul_le_mul_of_nonneg_left hb (unit u).1,
      mul_le_of_le_one_right hd (unit t).2, mul_le_of_le_one_right hd (unit u).2]
  unfold law
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hw.2),
    mul_le_mul_of_nonneg_left hp hw.1,mul_le_of_le_one_right hd hw.2]

/-! Ignore an initial segment, incomplete final windows or any other
common set of omitted positions. The normalizations can differ. -/

def rate (I : Finset ℕ) (P : ℕ → Prop) : ℝ := ((I.filter P).card:ℝ)/I.card

def joint (I : Finset ℕ) (X Y : ℕ → ℝ) (s t : ℝ) :=
  rate I fun i => X i ≤ s ∧ Y i ≤ t

def Fits (w r : ℝ) (I : Finset ℕ) (X Y : ℕ → ℝ) :=
  ∀ s t, |joint I X Y s t - law w s t| ≤ r

variable {w r d r' R : ℝ} {I J K : Finset ℕ} {P Q : ℕ → Prop} {X Y A B : ℕ → ℝ}

theorem rate_sum (I : Finset ℕ) (P : ℕ → Prop) :
    rate I P = (∑ i ∈ I, if P i then (1:ℝ) else 0)/I.card := by
  rw [Finset.sum_boole]; rfl

theorem rate_unit (I : Finset ℕ) (P : ℕ → Prop) : rate I P ∈ Icc (0:ℝ) 1 := by
  by_cases h : I.card = 0
  · simp [rate,h]
  refine ⟨by unfold rate; positivity,(div_le_one (by positivity : 0 < (I.card:ℝ))).mpr ?_⟩
  exact_mod_cast Finset.card_filter_le I P

theorem rate_mul (I : Finset ℕ) (P : ℕ → Prop) :
    rate I P * I.card = (I.filter P).card := by
  by_cases h : I.card = 0
  · simp [Finset.card_eq_zero.mp h]
  exact div_mul_cancel₀ _ (by positivity)

theorem compare (hi : K ⊆ I) (hj : K ⊆ J) (hi' : I.card ≤ R) (hj' : J.card ≤ R)
    (hR : 0 < R) (hk : R - K.card ≤ d*R) (h : ∀ i ∈ K, P i → Q i) :
    rate I P ≤ rate J Q + d := by
  have hc : I.filter P ⊆ J.filter Q ∪ (I \ K) := by
    intro i hu
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hu
    by_cases he : i ∈ K
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj he,h i he hp⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,he⟩)
  have hd : ((I.filter P).card:ℝ) ≤ (J.filter Q).card + ((I \ K).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hc).trans (Finset.card_union_le ..)
  have he : ((I \ K).card:ℝ) + K.card = I.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hi
  rw [← rate_mul,← rate_mul] at hd
  apply le_of_mul_le_mul_right _ hR
  linarith only [he,hd,hk,mul_le_mul_of_nonneg_left hj' (rate_unit J Q).1,
    mul_le_of_le_one_left (sub_nonneg.mpr hi') (rate_unit I P).2]

theorem Fits.mono (h : Fits w r I X Y) (hr : r ≤ r') : Fits w r' I X Y :=
  fun s t => (h s t).trans hr

theorem Fits.transfer (h : Fits w r I X Y) (hw : w ∈ Icc (0:ℝ) 1)
    (hi : K ⊆ I) (hj : K ⊆ J) (hi' : I.card ≤ R) (hj' : J.card ≤ R)
    (hR : 0 < R) (hk : R - K.card ≤ d*R) (hd : 0 ≤ r')
    (hx : ∀ i ∈ K, |X i-A i| ≤ r') (hy : ∀ i ∈ K, |Y i-B i| ≤ r') :
    Fits w (r+2*r'+d) J A B := by
  intro s t
  have ha : joint J A B s t ≤ joint I X Y (s+r') (t+r') + d := by
    refine compare hj hi hj' hi' hR hk ?_
    rintro i hi ⟨h₁,h₂⟩
    exact ⟨by linarith [(abs_le.mp (hx i hi)).2],by linarith [(abs_le.mp (hy i hi)).2]⟩
  have hb : joint I X Y (s-r') (t-r') ≤ joint J A B s t + d := by
    refine compare hi hj hi' hj' hR hk ?_
    rintro i hi ⟨h₁,h₂⟩
    exact ⟨by linarith [(abs_le.mp (hx i hi)).1],by linarith [(abs_le.mp (hy i hi)).1]⟩
  apply abs_le.mpr
  constructor
  · linarith only [hb,(abs_le.mp (h (s-r') (t-r'))).1,law_step hw hd
      (le_of_eq (sub_add_cancel s r').symm) (le_of_eq (sub_add_cancel t r').symm)]
  linarith only [ha,(abs_le.mp (h (s+r') (t+r'))).2,law_step hw hd
    (le_refl (s+r')) (le_refl (t+r'))]

theorem Fits.restrict (h : Fits w r I X Y) (hw : w ∈ Icc (0:ℝ) 1)
    (hi : J ⊆ I) (hp : 0 < (I.card:ℝ)) (hm : (I.card:ℝ)-J.card ≤ d*I.card) :
    Fits w (r+d) J X Y := by
  have ht : (J.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hi
  simpa using h.transfer (A := X) (B := Y) hw hi (Finset.Subset.refl _) le_rfl ht hp hm
    (le_refl 0) (by simp) (by simp)

end
end Tidal.Percentile
