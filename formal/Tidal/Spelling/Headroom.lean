import Tidal.Spelling.Edges

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {u : ℕ → Bool} {k : ℕ} {S T : Set ℝ}

def room (up bit : Bool) (t : ℝ) :=
  if up then (if bit then 1-t else 1+median-t) else (if bit then 1-median+t else t)

/-- The cut points use just one digit, or two following a zero. -/
def cut (b : Bool) (j : ℕ) : ℝ := if b then 1/j else 1-1/j

def Covers (b : Bool) (S T : Set ℝ) :=
  ∀ x ∈ T, ∃ y ∈ S, ∀ j : ℕ, 2 ≤ j →
    (y ≤ cut b j → x ≤ cut b j) ∧ (cut b j ≤ y → cut b j ≤ x)

theorem Covers.same (b : Bool) (S : Set ℝ) : Covers b S S :=
  fun x hx => ⟨x,hx,fun _ _ => ⟨id,id⟩⟩

theorem Covers.above {b : Bool} (h : Covers b S T) (j : ℕ) (hj : 2 ≤ j)
    {r : ℝ} (hr : cut b j = r) (ha : ∀ t ∈ S, r ≤ t) (x : ℝ) (hx : x ∈ T) : r ≤ x := by
  subst r
  obtain ⟨y,hy,hh⟩ := h x hx
  exact (hh j hj).2 (ha y hy)

theorem Covers.below {b : Bool} (h : Covers b S T) (j : ℕ) (hj : 2 ≤ j)
    {r : ℝ} (hr : cut b j = r) (ha : ∀ t ∈ S, t ≤ r) (x : ℝ) (hx : x ∈ T) : x ≤ r := by
  subst r
  obtain ⟨y,hy,hh⟩ := h x hx
  exact (hh j hj).1 (ha y hy)

private theorem fits {V : Set ℝ} {r D : ℝ} (hs : S ⊆ V)
    (hv : phase V ≤ ENNReal.ofReal (r*peak k)) (hd : r ≤ 1.197*D) :
    phase S ≤ ENNReal.ofReal (1.197*D*peak k) :=
  (measure_mono hs).trans (hv.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hd (peak_pos _).le)))

private theorem on_part {V W : Set ℝ} {r D : ℝ} (hs : S ⊆ V)
    (ht : ∀ x ∈ S, x ∈ W) (hv : phase (V ∩ W) ≤ ENNReal.ofReal (r*peak k)) (hd : r ≤ 1.197*D) :
    phase S ≤ ENNReal.ofReal (1.197*D*peak k) := fits (subset_inter hs (fun x hx => ht x hx)) hv hd

private theorem full (u : ℕ → Bool) (k : ℕ) :
    phase (target u k) ≤ ENNReal.ofReal (1*peak k) := by simpa using length u k

private theorem upper_one (hk : 0 < k) (hu : u 0 = true) (h : S.Nonempty)
    (hs : S ⊆ target u k) (hT : T ⊆ target u k) (hc : Covers (u 0) S T) :
    ∃ t ∈ S, phase T ≤ ENNReal.ofReal (1.197*(1-t)*peak k) := by
  rw [hu] at hc
  by_cases he : ∃ t ∈ S, t ≤ 1/7
  · obtain ⟨t,ht,he⟩ := he
    exact ⟨t,ht,fits hT (full u k) (by linarith)⟩
  push Not at he
  by_cases hh : ∃ t ∈ S, t ≤ 1/3
  · obtain ⟨t,ht,hh⟩ := hh
    refine ⟨t,ht,on_part hT (fun x hx => ?_)
      (clipped (r := 77/100) hk hu (by norm_num : 3 ≤ 7)
        (by constructor <;> norm_num) (by norm_num)) (by linarith)⟩
    exact hc.above 7 (by decide) (r := 1/7) (by norm_num [cut]) (fun y hy => (he y hy).le) x hx
  push Not at hh
  obtain ⟨t,ht⟩ := h
  refine ⟨t,ht,on_part hT (fun x hx => ?_)
    (clipped (r := 3/5) hk hu (by norm_num : 3 ≤ 3)
      (by constructor <;> norm_num) (by norm_num))
    (by linarith [first_true hk hu (hs ht),threshold.1.2])⟩
  exact hc.above 3 (by decide) (r := 1/3) (by norm_num [cut]) (fun y hy => (hh y hy).le) x hx

private theorem lower_one (hk : 0 < k) (hu : u 0 = true) (h : S.Nonempty)
    (hp : S ⊆ Ioo (0:ℝ) 1)
    (hT : T ⊆ target u k) (hc : Covers (u 0) S T) :
    ∃ t ∈ S, phase T ≤ ENNReal.ofReal (1.197*(1-median+t)*peak k) := by
  rw [hu] at hc
  by_cases he : ∃ t ∈ S, 1/4 ≤ t
  · obtain ⟨t,ht,he⟩ := he
    exact ⟨t,ht,fits hT (full u k) (by linarith [threshold.1.2])⟩
  push Not at he
  by_cases hh : ∃ t ∈ S, 1/6 ≤ t
  · obtain ⟨t,ht,hh⟩ := hh
    refine ⟨t,ht,on_part hT (fun x hx => ?_)
      (after_one hk hu (by norm_num : (2:ℝ) ≤ 4)) ?_⟩
    · exact hc.below 4 (by decide) (r := 1/4) (by norm_num [cut]) (fun y hy => (he y hy).le) x hx
    unfold Alternation.approx
    linarith only [hh,threshold.1.2]
  push Not at hh
  obtain ⟨t,ht⟩ := h
  refine ⟨t,ht,on_part hT (fun x hx => ?_)
    (after_one hk hu (by norm_num : (2:ℝ) ≤ 6)) ?_⟩
  · exact hc.below 6 (by decide) (r := 1/6) (by norm_num [cut]) (fun y hy => (hh y hy).le) x hx
  unfold Alternation.approx
  linarith only [(hp ht).1,threshold.1.2]

private theorem left_closed (hk : 0 < k) (hu : u 0 = false) :
    phase (target u k ∩ Ici (1/2)) ≤ ENNReal.ofReal (732/1000*peak k) := by
  refine le_trans (measure_mono_ae ?_) (leading_zero hk hu).2.1
  have hn : ∀ᵐ x ∂phase, x ≠ 1/2 := ae_restrict_of_ae (by simp [ae_iff])
  exact hn.mono fun _ h he => ⟨he.1,lt_of_le_of_ne he.2 h.symm⟩

private theorem upper_zero (hk : 0 < k) (hu : u 0 = false) (h : S.Nonempty)
    (hp : S ⊆ Ioo (0:ℝ) 1)
    (hT : T ⊆ target u k) (hc : Covers (u 0) S T) :
    ∃ t ∈ S, phase T ≤ ENNReal.ofReal (1.197*(1+median-t)*peak k) := by
  rw [hu] at hc
  by_cases he : ∃ t ∈ S, t ≤ 1/2
  · obtain ⟨t,ht,he⟩ := he
    exact ⟨t,ht,fits hT (full u k) (by linarith [threshold.1.1])⟩
  push Not at he
  by_cases hh : ∃ t ∈ S, t ≤ 4/5
  · obtain ⟨t,ht,hh⟩ := hh
    refine ⟨t,ht,on_part hT (fun x hx => ?_)
      (left_closed hk hu)
      (by linarith [threshold.1.1])⟩
    exact hc.above 2 (by decide) (r := 1/2) (by norm_num [cut]) (fun y hy => (he y hy).le) x hx
  push Not at hh
  by_cases hj : ∃ t ∈ S, t ≤ 6/7
  · obtain ⟨t,ht,hj⟩ := hj
    refine ⟨t,ht,on_part hT (fun x hx => hc.above 5 (by decide) (r := 4/5)
      (by norm_num [cut]) (fun y hy => (hh y hy).le) x hx)
      (top_edge (b := 4/5) hk hu (by norm_num) (by norm_num)) ?_⟩
    unfold Alternation.approx
    linarith only [hj,threshold.1.1]
  push Not at hj
  obtain ⟨t,ht⟩ := h
  refine ⟨t,ht,on_part hT (fun x hx => hc.above 7 (by decide) (r := 6/7)
    (by norm_num [cut]) (fun y hy => (hj y hy).le) x hx)
    (top_edge (b := 6/7) hk hu (by norm_num) (by norm_num)) ?_⟩
  unfold Alternation.approx
  linarith only [(hp ht).2,threshold.1.1]

private theorem lower_zero (hk : 0 < k) (hu : u 0 = false) (h : S.Nonempty)
    (hs : S ⊆ target u k) (hT : T ⊆ target u k) (hc : Covers (u 0) S T) :
    ∃ t ∈ S, phase T ≤ ENNReal.ofReal (1.197*t*peak k) := by
  rw [hu] at hc
  by_cases he : ∃ t ∈ S, 4/5 ≤ t
  · obtain ⟨t,ht,he⟩ := he
    exact ⟨t,ht,fits hT (leading_zero hk hu).1 (by linarith)⟩
  push Not at he
  by_cases hh : ∃ t ∈ S, 2/3 ≤ t
  · obtain ⟨t,ht,hh⟩ := hh
    exact ⟨t,ht,on_part hT (fun x hx => hc.below 5 (by decide) (r := 4/5)
      (by norm_num [cut]) (fun y hy => (he y hy).le) x hx)
      (middle_edge hk hu).2 (by linarith)⟩
  push Not at hh
  by_cases hj : ∃ t ∈ S, 1/2 ≤ t
  · obtain ⟨t,ht,hj⟩ := hj
    exact ⟨t,ht,on_part hT (fun x hx => hc.below 3 (by decide) (r := 2/3)
      (by norm_num [cut]) (fun y hy => (hh y hy).le) x hx)
      (middle_edge hk hu).1 (by linarith)⟩
  push Not at hj
  obtain ⟨t,ht⟩ := h
  exact ⟨t,ht,on_part hT (fun x hx => hc.below 2 (by decide) (r := 1/2)
      (by norm_num [cut]) (fun y hy => (hj y hy).le) x hx)
    (bottom_edge hk hu) (by linarith [(first_false hk hu (hs ht)).1,threshold.1.1])⟩

/-- Some tail pays for the entire set. Its distance to the nearest
possible predecessor in a different digit is at least the given room. -/
theorem headroom (up : Bool) (hk : 0 < k) (h : S.Nonempty)
    (hp : S ⊆ Ioo (0:ℝ) 1) (hs : S ⊆ target u k)
    (hT : T ⊆ target u k) (hc : Covers (u 0) S T) :
    ∃ t ∈ S, phase T ≤ ENNReal.ofReal (1.197*room up (u 0) t*peak k) := by
  cases up <;> cases hu : u 0
  · exact lower_zero hk hu h hs hT hc
  · exact lower_one hk hu h hp hT hc
  · exact upper_zero hk hu h hp hT hc
  exact upper_one hk hu h hs hT hc

end
end Tidal.Spelling
