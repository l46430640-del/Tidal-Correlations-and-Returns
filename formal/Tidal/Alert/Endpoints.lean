import Tidal.Alert.Search

open Set Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover

variable {x y z r : ℝ} {n i : ℕ} {α : Type} {f : Bool × ℕ → α}

/-- Even if the instrument reports a rational number, a certified
interval never needs the convention for division by zero. -/
theorem certain.valid (h : certain x r n) (hr : 0 < r) (hz : |z-x| ≤ r)
    (hi : i ≤ n) : gaussMap^[i] z ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨u,hu,hl,ht⟩ := exists_irrational_btwn (show x-r < x+r by linarith)
  have hv := (certain_iff hr.le).mp h
  have he := hv u (abs_le.mpr (by constructor <;> linarith))
  have hw := hv z hz
  have hd : 0 < digit z i := by
    rw [(hw.2 i hi).2,← (he.2 i hi).2,← Point.nat_digit ⟨he.1,hu⟩]
    exact (digits u i).pos
  cases i with
  | zero => exact hw.1
  | succ i =>
    rw [Function.iterate_succ_apply']
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,Int.fract_lt_one _⟩
    intro h₀
    rw [digit,Function.iterate_succ_apply',← h₀,div_zero,Nat.floor_zero] at hd
    exact hd.false

theorem endpoints (hr : 0 < r) :
    certain x r n ↔ ∀ i ≤ n, gaussMap^[i] (x-r) ∈ Ioo (0:ℝ) 1 ∧
      gaussMap^[i] (x+r) ∈ Ioo (0:ℝ) 1 ∧ row (x-r) i = row (x+r) i := by
  constructor
  · intro h i hi
    exact ⟨h.valid hr (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hr]) hi,
      h.valid hr (by rw [add_sub_cancel_left,abs_of_pos hr]) hi,h.2.2 _ hi⟩
  intro h
  exact ⟨(h 0 (by omega)).1.1,(h 0 (by omega)).2.1.2,fun i hi => (h i hi).2.2⟩

/-- The comparison too can be made solely on endpoints. Any choice
inside the two intervals gives the same offsets. -/
theorem Found.stable (h : Found f x y r n) {u v : ℝ} (hu : |u-x| ≤ r) (hv : |v-y| ≤ r) :
    split f u v n := by
  have hx : |x-u| ≤ r := by rwa [abs_sub_comm]
  have hy : |y-v| ≤ r := by rwa [abs_sub_comm]
  have ht := (transfer (a := 0) (x := u) (y := v) hx hy h.1 h.2.1).mp h.2.2
  simpa only [split,zero_add] using ht

end
end Tidal.Alert
