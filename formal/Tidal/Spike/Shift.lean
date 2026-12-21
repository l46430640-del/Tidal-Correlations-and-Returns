import Tidal.Latitude.Clocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

theorem congr (h : frequencyAt N b c P d) (h' : ∀ᶠ i in atTop, P i ↔ Q i) :
    frequencyAt N b c Q d :=
  h.squeeze h (h'.mono fun _ hi => hi.mp) (h'.mono fun _ hi => hi.mpr)

theorem two_step (b : Bool) (i : ℕ) : side b (i+2) = side b i := by rw [side_add]; rfl

theorem bounds (b c : Bool) (P : ℕ → Prop) (n : ℕ) :
    events b c P n ≤ n := by
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

theorem shift_identity (b c : Bool) (P : ℕ → Prop) (n : ℕ) :
    events b c P 2 + events b c (fun i => P (i+2)) n =
      events b c P n + events (side b n) c (fun i => P (n+i)) 2 := by
  have he : events b c P (2+n) = events b c P (n+2) := by rw [add_comm]
  rw [events,events,Finset.sum_range_add,Finset.sum_range_add] at he
  unfold events
  simpa only [show ∀ i, side b (2+i) = side b i from fun i => by rw [add_comm,two_step],
    show ∀ i, side b (n+i) = side (side b n) i from side_add b n,
    show ∀ i, P (2+i) = P (i+2) from fun i => congrArg P (Nat.add_comm 2 i)] using he

theorem shift (h : frequencyAt N b c P d) :
    frequencyAt N b c (fun i => P (i+2)) d := by
  have hq := tendsto_id.const_div_atTop (2:ℝ)
  unfold frequencyAt at *
  have hl := h.sub hq
  have hu := h.add hq
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [id,← sub_div]
    apply div_le_div_of_nonneg_right _ hs.le
    have hh := bounds b c P 2
    rw [Nat.cast_ofNat] at hh
    linarith only [shift_identity b c P (N s),hh,
      positive_events (side b (N s)) c (fun i => P (N s+i)) 2]
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [id,← add_div]
  apply div_le_div_of_nonneg_right _ hs.le
  have hh := bounds (side b (N s)) c (fun i => P (N s+i)) 2
  rw [Nat.cast_ofNat] at hh
  linarith only [shift_identity b c P (N s),hh,positive_events b c P 2]

end
end Tidal.Spike
