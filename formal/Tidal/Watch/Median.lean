import Tidal.Watch.Rollover

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y a b : ℝ} {i k j : ℕ}

/-- A report may be rational. Only the tail beyond the requested
finite word must stay inside the open unit interval. -/
theorem cylinder_step (hx : Point x) (hy : y ∈ cyl x k) (hi : i < k) :
    gaussMap^[i] y ∈ Ioo (0:ℝ) 1 ∧ gaussMap^[i+1] y ∈ Ioo (0:ℝ) 1 ∧
    1/gaussMap^[i] y = digit x i + gaussMap^[i+1] y ∧ digit y i = digit x i := by
  obtain ⟨t,ht,rfl⟩ := hy
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [show i+1+j = i+j.succ by omega] at hj
  subst k
  let a := digits x
  let u := gaussWord (digitPrefix (shiftDigits (shiftDigits a i) 1) j) t
  have hu : u ∈ Ioo (0:ℝ) 1 := gaussWord_mem_open_unit _ (digitPrefix_positive _ _) ht
  have hd : 1 ≤ (a i : ℕ) := (a i).pos
  have ha := gaussWord_mem_open_unit [(a i : ℕ)] (by simpa using hd) hu
  change gaussInv (a i : ℕ) u ∈ Ioo (0:ℝ) 1 at ha
  have he : gaussMap^[i] (gaussWord (digitPrefix a (i+j.succ)) t) = gaussInv (a i : ℕ) u := by
    rw [digitPrefix_add,gaussWord_append,digitPrefix_succ,gaussWord]
    have hc := cancel_word (digitPrefix a i) (digitPrefix_positive _ _) ha
    rw [digitPrefix_length] at hc
    exact hc
  have hd' : 1/gaussInv (a i : ℕ) u = digit x i + u := by
    rw [gaussInv,one_div_one_div]
    exact congrArg (fun n : ℕ => (n:ℝ)+u) (hx.nat_digit i)
  change gaussMap^[i] (gaussWord (word x (i+j.succ)).val t) = gaussInv (a i : ℕ) u at he
  unfold digit
  rw [Function.iterate_succ_apply',he,gaussMap_gaussInv_nat hu hd,hd']
  refine ⟨ha,hu,rfl,(Nat.floor_eq_iff (by have := hu.1; positivity)).mpr ?_⟩
  exact ⟨le_add_of_nonneg_right hu.1.le,add_lt_add_right hu.2 _⟩

private theorem reflect {u v : ℝ} {d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : 1/a = d+u) (hf : 1/b = d+v) (h : median ∈ uIcc a b) :
    d = 2 ∧ median ∈ uIcc u v := by
  have hc {a b u v : ℝ} (ha : 0 < a) (hu : u < 1) (hv : 0 < v)
      (he : 1/a = d+u) (hf : 1/b = d+v) (hl : a ≤ median) (hr : median ≤ b) :
      d = 2 ∧ median ∈ Icc v u := by
    obtain ⟨hm,h₁,hm'⟩ := Watch.median_reciprocal
    have h₂ := one_div_le_one_div_of_le ha hl
    have h₃ := one_div_le_one_div_of_le hm hr
    rw [he,hm'] at h₂
    rw [hf,hm'] at h₃
    have hd : 1 < (d:ℝ) ∧ (d:ℝ) < 3 := ⟨by linarith,by linarith⟩
    have ht : 1 < d ∧ d < 3 := by exact_mod_cast hd
    have hw : d = 2 := by omega
    rw [hw,Nat.cast_ofNat] at h₂ h₃
    exact ⟨hw,le_of_add_le_add_left h₃,le_of_add_le_add_left h₂⟩
  rw [mem_uIcc]
  rcases mem_uIcc.mp h with h|h
  · exact (hc ha hu.2 hv.1 he hf h.1 h.2).imp_right Or.inr
  exact (hc hb hv.2 hu.1 hf he h.1 h.2).imp_right Or.inl

theorem locked (hx : Point x) (hy : y ∈ cyl x k)
    (h : bit (gaussMap^[i] x) ≠ bit (gaussMap^[i] y)) (hij : i ≤ j) (hjk : j < k) :
    digit x j = 2 := by
  have hs {n} (hn : n < k) (ha : median ∈ uIcc (gaussMap^[n] x) (gaussMap^[n] y)) :
      digit x n = 2 ∧ median ∈ uIcc (gaussMap^[n+1] x) (gaussMap^[n+1] y) := by
    obtain ⟨ha',hb,he,_⟩ := cylinder_step hx hy hn
    exact reflect (hx.iter _).1.1 ha'.1 (hx.iter _).1 hb (hx.reciprocal n) he ha
  apply (hs hjk ?_).1
  induction j,hij using Nat.le_induction with
  | base =>
    rw [mem_uIcc]
    unfold bit at h
    by_cases ha : gaussMap^[i] x < median
    · exact Or.inl ⟨ha.le,le_of_not_gt fun hb => h ((decide_eq_true ha).trans (decide_eq_true hb).symm)⟩
    exact Or.inr ⟨le_of_not_gt fun hb =>
      h ((decide_eq_false ha).trans (decide_eq_false hb.not_gt).symm),le_of_not_gt ha⟩
  | succ j _ ih => exact (hs (by omega) (ih (by omega))).2

end
end Tidal.Watch
