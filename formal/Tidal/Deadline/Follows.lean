import Tidal.Deadline.Sites

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y r t : ℝ} {n : ℕ}

def Includes (x y : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ t ∈ sites i, (x < t ↔ y < t) ∧ (x ≤ t ↔ y ≤ t)

def Follows (x y : ℝ) (n : ℕ) :=
  ∀ i ≤ n, (∀ j < i, bit (gaussMap^[j] x) = false) →
    bit (gaussMap^[i] y) = bit (gaussMap^[i] x) ∧
      (bit (gaussMap^[i] x) = false → digit y i = digit x i)

theorem Includes.bit_eq (h : Includes x y n) : bit y = bit x := by
  simp only [bit,(h 0 (Nat.zero_le _) median (by simp [sites])).1]

private theorem step_eq (hx : x < 1) (h : bit x = false) :
    0 < x ∧ (digit x 0 = 1 ∨ digit x 0 = 2) ∧ (digit x 0 = 2 ↔ x ≤ 1/2) := by
  have he : median ≤ x := le_of_not_gt (fun hi => by simp [bit,hi] at h)
  have hp : 0 < x := Fluctuation.mark.1.trans_le he
  have hl : 1 ≤ digit x 0 := Nat.le_floor (by
    rw [Function.iterate_zero_apply,Nat.cast_one,le_div_iff₀ hp]; linarith)
  have hh : digit x 0 < 3 := (Nat.floor_lt (by positivity : 0 ≤ 1/x)).mpr (by
    rw [Nat.cast_ofNat,div_lt_iff₀ hp]; linarith only [he,Streak.center.1])
  refine ⟨hp,by omega,?_⟩
  unfold digit
  rw [Function.iterate_zero_apply,Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,
    le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · rintro ⟨_,_⟩
    linarith
  intro h
  constructor <;> linarith only [h,he,Streak.center.1]

private theorem tail_eq (hx : 0 < x) : gaussMap x = 1/x-digit x 0 := by
  rw [gaussMap,Int.fract,← Int.natCast_floor_eq_floor (by positivity)]
  rfl

theorem Includes.branch (h : Includes x y n) (hx : x < 1) (hy : y < 1)
    (hb : bit x = false) : digit y 0 = digit x 0 := by
  obtain ⟨_,hu,hh⟩ := step_eq hx hb
  obtain ⟨_,hv,hk⟩ := step_eq hy (h.bit_eq.trans hb)
  have he := hh.trans (((h 0 (Nat.zero_le _) (1/2) (by simp [sites])).2).trans hk.symm)
  omega

theorem Includes.next (h : Includes x y (n+1)) (hx : x < 1) (hy : y < 1)
    (hb : bit x = false) : Includes (gaussMap x) (gaussMap y) n := by
  obtain ⟨hx',hu,_⟩ := step_eq hx hb
  have hy' := (step_eq hy (h.bit_eq.trans hb)).1
  have hd := (h.branch hx hy hb).symm
  intro i hi t ht
  have hp : 0 < t + (digit x 0:ℝ) := by have := site_pos ht; positivity
  have hg : 1/(digit x 0+t:ℝ) ∈ sites (i+1) := by
    rcases hu with hu|hu
    · rw [hu,Nat.cast_one,sites]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    rw [hu,Nat.cast_ofNat,sites]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  have hv := h _ (Nat.succ_le_succ hi) _ hg
  rw [tail_eq hx',tail_eq hy',← hd,sub_lt_iff_lt_add,sub_lt_iff_lt_add,
    sub_le_iff_le_add,sub_le_iff_le_add,div_lt_iff₀ hx',div_lt_iff₀ hy',
    div_le_iff₀ hx',div_le_iff₀ hy',← div_lt_iff₀' hp,← div_lt_iff₀' hp,
    ← div_le_iff₀' hp,← div_le_iff₀' hp,add_comm t]
  simpa only [not_le,not_lt] using And.intro (not_congr hv.2) (not_congr hv.1)

/-- After a free look at one more bit, zeros allow the look to
continue up to and including the next one. -/
theorem Includes.follows (h : Includes x y n) (hx : x < 1) (hy : y < 1) :
    Follows x y n := by
  intro i hi hb
  induction i generalizing n x y with
  | zero => exact ⟨h.bit_eq,h.branch hx hy⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Echo.next_digit,Echo.next_digit]
      exact ih (h.next hx hy (hb 0 (by omega))) (Int.fract_lt_one _) (Int.fract_lt_one _)
        (by omega) (fun j hj => by
          simpa only [Function.iterate_succ_apply] using (hb (j+1) (by omega)))

theorem following (hx : Point x) (hr : 0 < r) (he : x ∉ guards r)
    (hz : |x-y| ≤ (shrink n r)^2) :
    y ∈ Ioo (0:ℝ) 1 ∧ bit y = bit x ∧ digit y 0 = digit x 0 ∧
    preview y = flag (gaussMap x) ∧ Follows (gaussMap x) (gaussMap y) n := by
  have ho := original he
  have hi := safe hx hr ho (hz.trans (pow_le_pow_left₀ (shrink_pos n hr).le (shrink_bound n hr) _))
  refine ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,Includes.follows ?_
    (Int.fract_lt_one _) (Int.fract_lt_one _)⟩
  intro i hi' t ht
  have hh : r ≤ x := by
    have hg : r+r^2 < x := lt_of_not_ge fun h => ho (.inl (.inl (.inl
      (.inl (.inl ⟨hx.1.1.le,h⟩)))))
    linarith [sq_nonneg r]
  rw [tail_eq hx.1.1,tail_eq hi.1.1]
  exact at_cut hx.1.1 hi.1.1 (site_pos ht) (shrink_pos i hr)
    ((shrink_bound i hr).trans hh) hi.2.2.1.symm
    (hz.trans (pow_le_pow_left₀ (shrink_pos _ hr).le (shrink_le hi' hr) _))
    (fun h => he (.inr (mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨t,ht,h⟩⟩)))

end
end Tidal.Deadline
