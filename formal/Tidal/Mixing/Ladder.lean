import Tidal.Mixing.Variance

open Set Filter Topology Real
namespace Tidal.Mixing
noncomputable section
open BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Interpolate on the first indices on which the expected number of
visits reaches the squares. The targets need not be nested. -/

open Deviation
variable {A : Targets}

structure Ladder (A : Targets) (m : ℕ → ℕ) : Prop where
  least : ∀ j n, m j ≤ n ↔ (j:ℝ)^2 ≤ mean A n
  upper : ∀ j, mean A (m j) ≤ (j:ℝ)^2+1

theorem mean_nonneg (A : Targets) (n : ℕ) : 0 ≤ mean A n := Finset.sum_nonneg
  fun _ _ => measureReal_nonneg

theorem ladder (h : Tendsto (mean A) atTop atTop) : ∃ m, Ladder A m := by
  have he (j : ℕ) : ∃ n, (j:ℝ)^2 ≤ mean A n :=
    (h.eventually (eventually_ge_atTop _)).exists
  refine ⟨fun j => Nat.find (he j),fun j n =>
    ⟨fun hb => (Nat.find_spec (he j)).trans (mean_mono _ hb),Nat.find_min' (he j)⟩,?_⟩
  intro j
  cases hz : Nat.find (he j) with
  | zero => simp only [mean,Finset.range_zero,Finset.sum_empty]; positivity
  | succ n =>
    have ht := lt_of_not_ge (Nat.find_min (he j) (m := n) (by omega))
    rw [mean,Finset.sum_range_succ]
    exact add_le_add ht.le measureReal_le_one

namespace Ladder
variable {m : ℕ → ℕ} (h : Ladder A m)
include h

theorem lower (j : ℕ) : (j:ℝ)^2 ≤ mean A (m j) := (h.least j _).mp le_rfl

theorem pos {j : ℕ} (hj : 0 < j) : 0 < mean A (m j) := (sq_pos_of_pos
  (Nat.cast_pos.mpr hj)).trans_le (h.lower _)

theorem ratio : Tendsto (fun j => mean A (m (j+1))/mean A (m j)) atTop (𝓝 1) := by
  have ht : Tendsto (fun j : ℕ => (((j:ℝ)+2)/j)^2) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one,one_pow] using ((tendsto_natCast_div_add_atTop (2:ℝ)).inv₀
      one_ne_zero).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop 0] with j hj
    have he := h.lower (j+1)
    push_cast at he
    exact (one_le_div (h.pos hj)).mpr ((h.upper j).trans (by linarith only [he,Nat.cast_nonneg (α := ℝ) j]))
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [div_pow]
  have he := h.upper (j+1)
  push_cast at he
  exact div_le_div₀ (by positivity) (by linarith only [he,Nat.cast_nonneg (α := ℝ) j])
    (by positivity) (h.lower j)

theorem between {N n : ℕ} (hn : m N ≤ n) : ∃ j ≥ N, m j ≤ n ∧ n < m (j+1) := by
  let s := √(mean A n)
  have hi := mean_nonneg A n
  have he (j : ℕ) : m j ≤ n ↔ (j:ℝ) ≤ s :=
    (h.least j n).trans (le_sqrt (by positivity) hi).symm
  refine ⟨⌊s⌋₊,Nat.le_floor ((he _).mp hn),(he _).mpr (Nat.floor_le (sqrt_nonneg _)),?_⟩
  exact lt_of_not_ge fun hh => (Nat.lt_floor_add_one s).not_ge
    (by simpa using (he _).mp hh)

theorem interpolate (p : Pair)
    (ht : Tendsto (fun j => hits A (m j) p/mean A (m j)) atTop (𝓝 1)) :
    Tendsto (fun n => hits A n p/mean A n) atTop (𝓝 1) := by
  have hp (n) : 0 ≤ hits A n p := Finset.sum_nonneg fun _ _ => (mark_bounds ..).1
  have hl := ht.div h.ratio one_ne_zero
  have hu := (ht.comp (tendsto_add_atTop_nat 1)).mul h.ratio
  rw [div_one] at hl
  rw [mul_one] at hu
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_const_lt hb)
    filter_upwards [eventually_ge_atTop (m (N+1))] with n hn
    obtain ⟨j,hj,ha,hb⟩ := h.between hn
    have he := hN j (by omega)
    rw [Pi.div_apply,div_div_div_cancel_right₀ (h.pos (by omega : 0 < j)).ne'] at he
    exact he.trans_le (div_le_div₀ (hp _) (hits_mono A p ha)
      ((h.pos (by omega : 0 < j)).trans_le (mean_mono _ ha)) (mean_mono A hb.le))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually_lt_const hb)
  filter_upwards [eventually_ge_atTop (m (N+1))] with n hn
  obtain ⟨j,hj,ha,hb⟩ := h.between hn
  have he := hN j (by omega)
  simp only [Function.comp_apply,div_mul_div_cancel₀ (h.pos (Nat.succ_pos j)).ne'] at he
  exact lt_of_le_of_lt (div_le_div₀ (hp _) (hits_mono A p hb.le) (h.pos (by omega : 0 < j))
    (mean_mono A ha)) he

end Ladder

end
end Tidal.Mixing
