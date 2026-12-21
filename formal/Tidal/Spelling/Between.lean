import Tidal.Spelling.Packet
import Tidal.Scale.Secant
import Tidal.Scale.Width

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {x σ r L V l m b : ℝ} {f : ℝ → ℝ} {A : Set ℝ} {k : ℕ} {i : ℕ × ℕ}

variable {M : ℕ → Prop}

private def steps (σ x : ℝ) (A : Set ℝ) (M : ℕ → Prop) (i : ℕ × ℕ) :=
  (fun y => σ*(y-x)) '' packet x A M i

private theorem reserves (hx : Point x) (hs : Streak.Sign σ)
    (hp : ∀ y ∈ A, 0 < σ*(y-x) ∧ Neighbor x y)
    (hl : CoversLength (steps σ x A M) i L) :
    Financed σ x i.1 (packet x A M i) L (M i.1) := by
  intro y hy D hd
  obtain ⟨hu,hh⟩ := hp y hy.1
  obtain ⟨hf,hg,hm⟩ := hh.info hx (witness_depth hy)
  have ho := Streak.monotone hx hh.point (same_word.mpr (hh.point.eq_word hf).symm) hs hu
  have h₀ := hd _ ⟨hh.point,hx,hg.symm,hm _ (by omega),ho⟩ (hx.mem _) (fun _ => rfl)
  have hv : |y-x| = σ*(y-x) := by
    rcases hs with rfl|rfl
    · rw [one_mul,abs_of_pos (by linarith)]
    rw [neg_one_mul,abs_of_neg (by linarith)]
  refine le_trans (le_of_eq (by ring : D = σ*(y-x)-(σ*(y-x)-D)))
    (hl _ (mem_image_of_mem _ hy) _ (by linarith) ?_)
  rintro j hij _ ⟨z,hz,rfl⟩ hut
  have he : y ≠ z := by
    rintro rfl
    exact hij (hy.2.symm.trans hz.2)
  obtain ⟨hu',hh'⟩ := hp z hz.1
  have hw : z ∈ uIcc x y ∧ 0 < σ*(y-z) ∧ |y-z| = σ*(y-z) := by
    rw [uIcc_eq_union,mem_union,mem_Icc,mem_Icc]
    rcases hs with rfl|rfl
    · have hlt := lt_of_le_of_ne (show z ≤ y by linarith) he.symm
      refine ⟨.inl ⟨by linarith,by linarith⟩,by linarith,?_⟩
      rw [one_mul,abs_of_pos (by linarith)]
    have hlt := lt_of_le_of_ne (show y ≤ z by linarith) he
    refine ⟨.inr ⟨by linarith,by linarith⟩,by linarith,?_⟩
    rw [neg_one_mul,abs_of_neg (by linarith)]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := separated hx (fun y hy => (hp _ hy).2)
    hy hz.1 (show i ≠ key x M z by rwa [hz.2]) hw.1
  have ho' := Streak.monotone hh'.point hh.point
    (same_word.mpr ((hh'.point.eq_word h₁).trans (hh.point.eq_word hf).symm)) hs hw.2.1
  have hv' := hd _ ⟨hh.point,hh'.point,h₂,h₃,ho'⟩ h₁ h₄
  linarith only [hv',hw.2.2]

/-- Charge disjoint open intervals on the phase line. The partition
may group all digits at any chosen depths. -/
theorem groups (M : ℕ → Prop) (hm : 0 ≤ m) (hx : Point x)
    (hs : Streak.Sign σ) (hr : 0 < r)
    (ha : ∀ y ∈ A, σ*(y-x) ∈ Ioo 0 r ∧ Neighbor x y)
    (hd : ∀ i : ℕ × ℕ, ∀ L : ℝ, 0 ≤ L →
      Financed σ x i.1 (packet x A M i) L (M i.1) →
      volume (packet x A M i) ≤ ENNReal.ofReal (m*L)) :
    volume A ≤ ENNReal.ofReal (m*r) := by
  let g (y : ℝ) := σ*(y-x)
  have hg (y z) : |g y-g z| = |y-z| := by
    unfold g
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul]
    rcases hs with rfl|rfl <;> simp
  have he : volume A ≤ volume (g '' A) := by
    have hv : ∀ z ∈ A, ∀ t ∈ A, |z-t| ≤ 1*|g z-g t| := by simp [hg]
    simpa using pull zero_le_one hv
  refine he.trans ((measure_mono (t := ⋃ i, steps σ x A M i) ?_).trans
    (tube_bound hr (by positivity) ?_ ?_))
  · rintro _ ⟨y,hy,rfl⟩
    exact mem_iUnion.mpr ⟨_,y,⟨hy,rfl⟩,rfl⟩
  · rintro _ _ ⟨y,hy,rfl⟩
    exact (ha _ hy.1).1.2
  intro i L hL hl
  have hv := reserves hx hs (fun y hy => ⟨(ha y hy).1.1,(ha y hy).2⟩) hl
  have hi : volume (g '' packet x A M i) ≤ ENNReal.ofReal 1 * volume (packet x A M i) :=
    Section.length_upper zero_le_one (by intros; simp [hg])
  rw [ENNReal.ofReal_one,one_mul] at hi
  exact hi.trans (hd i L hL hv)

/-- Charge disjoint open intervals on the phase line. -/
theorem phase_bound {e : ℕ} {q : ℝ} (hw : Matched e q) (hq : 0 ≤ q)
    (hx : Point x) (hk : 0 < k) (hs : Streak.Sign σ) (hr : 0 < r)
    (ha : ∀ y ∈ A, σ*(y-x) ∈ Ioo 0 r ∧ Witness x y k)
    (hd : ∀ y ∈ A, k ≤ dueOnes x y (gap x y-e)) :
    volume A ≤ ENNReal.ofReal (1.199*(q*peak k)*r) := by
  refine groups (merge x A) (by have := peak_pos k; positivity) hx hs hr
    (fun y hy => ⟨(ha y hy).1,(ha y hy).2.neighbor hk⟩) (fun _ _ hL hf => ?_)
  exact packet_bound hw hq hx hk hL (fun _ hy => (ha _ hy).2) hd hf

/-- Return to the amplitude coordinate only after summing the phase bounds. -/
theorem chart_bound (h : Scale.Calibrated V σ A f) (he : Scale.error V ≤ 1/100000)
    (hl : l ∈ A) (hr : r ∈ Ioc (0:ℝ) (1/100000)) (P : ℝ → Prop)
    (hb : 10001*m ≤ 9999*b)
    (hp : ∀ R > (0:ℝ), ∀ S : Set ℝ,
      (∀ y ∈ S, Point y ∧ σ*(y-f l) ∈ Ioo 0 R ∧ P y) → volume S ≤ ENNReal.ofReal (m*R)) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ A ∧ P (f (l+ε))}) ≤ ENNReal.ofReal (b*r) := by
  let g (t) := f (l+t)
  let W := Ioo (0:ℝ) r ∩ {ε | l+ε ∈ A ∧ P (g ε)}
  have hx := (h.2.2 _ hl).1
  have hx' := hx.1.1
  have hh (t) (ht : t ∈ insert (0:ℝ) W) : l+t ∈ A ∧ |f (l+t)-f l| ≤ 1/10000 := by
    rcases ht with rfl|ht
    · simp [hl]
    have hv := (h.gap (he.trans (by norm_num)) hl ht.2.1).2
    rw [abs_sub_comm,add_sub_cancel_left,abs_of_pos ht.1.1] at hv
    exact ⟨ht.2.1,by linarith only [hv,ht.1.2,hr.2]⟩
  have hs (t) (ht : t ∈ W) (u) (hu : u ∈ insert (0:ℝ) W) :=
    h.nearby he ht.2.1 (hh _ hu).1 hx' (hh _ (mem_insert_of_mem _ ht)).2 (hh _ hu).2
  let D := 3+f l
  have hd : 0 < D := by unfold D; positivity
  have hv := hr.1
  have hlower : ∀ t ∈ W, ∀ u ∈ W, |t-u| ≤ (0.9999*D)⁻¹*|g t-g u| := by
    intro t ht u hu
    rw [le_inv_mul_iff₀ (by positivity)]
    simpa only [g,D,add_sub_add_left_eq_sub,show (0.9999:ℝ) = 9999/10000 by norm_num] using
      (hs _ ht _ (mem_insert_of_mem _ hu)).1
  refine (pull (by positivity) hlower).trans ((mul_le_mul_right
    (hp (1.0001*D*r) (by positivity) (g '' W) ?_) _).trans ?_)
  · rintro _ ⟨t,ht,rfl⟩
    have hu := (hs _ ht 0 (mem_insert ..)).2
    rw [add_zero,add_sub_cancel_left,abs_of_pos ht.1.1] at hu
    refine ⟨(h.2.2 _ ht.2.1).1,⟨h.oriented hl ht.2.1 (by linarith only [ht.1.1]),?_⟩,ht.2.2⟩
    have hh : σ*(g t-f l) ≤ |g t-f l| := by
      rcases h.1 with h'|h'
      · rw [h',one_mul]
        exact le_abs_self _
      rw [h',neg_one_mul]
      exact neg_le_abs _
    refine hh.trans_lt (lt_of_le_of_lt hu ?_)
    rw [show (10001:ℝ)/10000 = 1.0001 by norm_num]
    exact mul_lt_mul_of_pos_left ht.1.2 (show 0 < 1.0001*D by positivity)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hd.le hv.le)]

/-- A direct bound for arbitrary subsets of the observed interval.
The phase map and the set of allowed steps need not be measurable. -/
theorem charged {e : ℕ} {q : ℝ} (hw : Matched e q) (hq : 0 ≤ q)
    {V l : ℝ} (h : Scale.Calibrated V σ A f) (he : Scale.error V ≤ 1/100000)
    (hl : l ∈ A) (hr : r ∈ Ioc (0:ℝ) (1/100000)) (hk : 0 < k) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ A ∧ k ≤ dueOnes (f l) (f (l+ε)) (gap (f l) (f (l+ε))-e)}) ≤
      ENNReal.ofReal (6/5*q*peak k*r) := by
  have hx := (h.2.2 _ hl).1
  have hp := peak_pos k
  refine chart_bound (m := 1.199*(q*peak k)) (b := 6/5*q*peak k) h he hl hr
    (fun y => k ≤ dueOnes (f l) y (gap (f l) y-e))
    (by linarith only [mul_nonneg hq hp.le]) ?_
  intro R hR S hs
  refine phase_bound hw hq hx hk h.1 hR (fun y hy => ?_) (fun _ hy => (hs _ hy).2.2)
  obtain ⟨hy,hu,hb⟩ := hs y hy
  exact ⟨hu,hy,fun hh => by have := hu.1; simp [hh] at this,hb.trans (counted _ _ (Nat.sub_le ..))⟩

theorem between_bound {V l : ℝ} (h : Scale.Calibrated V σ A f) (he : Scale.error V ≤ 1/100000)
    (hl : l ∈ A) (hr : r ∈ Ioc (0:ℝ) (1/100000)) (hk : 0 < k) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ A ∧ k ≤ between (f l) (f (l+ε))}) ≤
      ENNReal.ofReal (6/5*peak k*r) := by
  simpa only [mul_one,Nat.sub_zero,between] using charged certified zero_le_one h he hl hr hk

end
end Tidal.Spelling
