import Tidal.Tube.Distribution
import Tidal.Tube.Unpack

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! At every fixed resolution the accidental acceptance fraction
survives arbitrary adaptive sublinear deletions. The two readings
being paired need not have the same era index. -/

open Letter

variable {x y A C A' C' η : ℝ} {s t : Ranks.Alignment} {w z : ℕ → ℝ}
variable (b : Logbook A C x) (c : Logbook A' C' y)

theorem measured_pass (u : ℝ) (i j : ℕ) :
    pass u (phaseP (b.P i),c.reading j) =
      if |crosscheck b c i j| ≤ u then 1 else 0 := by
  have he : E (c.reading j) = c.E j := c.height j
  simp only [pass,F,unpack (b.P_pos i),he,crosscheck]
  rfl

theorem fixed (p : PairData x y) (hs : Matching s t) (u : ℝ) :
    Tendsto (accepted b c s t (fun _ => u)) atTop (𝓝 (probability u)) := by
  have he (q : Pair) : Ranks.ideal 1 q 0 = q := rfl
  have hc : ∀ᵐ q ∂invariant, ContinuousAt (fun v : Ranks.Window 1 => pass u (v 0))
      (Ranks.ideal 1 q) := by
    filter_upwards [pass_cont u] with q hq
    rw [← he q] at hq
    exact hq.comp (f := fun v : Ranks.Window 1 => v 0) (continuousAt_apply _ _)
  have hh := (p.continuous.along hs).limit (early_follows b) c.follows
    (F := fun v : Ranks.Window 1 => pass u (v 0)) (fun _ => pass_bound _ _) hc
  simp only [he,pass_mass] at hh
  apply hh.congr
  intro n
  simp only [Ranks.average,Ranks.sample,Function.comp_apply,Fin.val_zero,Nat.add_zero,
    measured_pass,accepted,decision]

theorem compare (s t : Ranks.Alignment) (h : w ≤ᶠ[atTop] z) :
    ∃ k : ℝ, ∀ N, accepted b c s t w N ≤ accepted b c s t z N + k/(s N).card := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine ⟨m*(2*1),fun N => ?_⟩
  rw [accepted,accepted,← add_div]
  refine div_le_div_of_nonneg_right (Ranks.finite_cost zero_le_one ?_ ?_ ?_ _) (Nat.cast_nonneg _)
  · intro i; unfold decision; split <;> norm_num
  · intro i; unfold decision; split <;> norm_num
  intro i hi
  unfold decision
  split
  next h => rw [if_pos (h.trans (hm i hi))]
  split <;> norm_num

theorem after_deletions (p : PairData x y) (hs : Matching s t) (hw : Tendsto w atTop (𝓝 η)) :
    Tendsto (accepted b c s t w) atTop (𝓝 (probability η)) := by
  have hc := distribution_lipschitz.continuous.tendsto η
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u,hu,h⟩ := ((eventually_mem_nhdsWithin (a := η) (s := Iio η)).and
      ((hc.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨k,hk⟩ := compare b c s t (hw.eventually_const_le hu)
    have ht := (fixed b c p hs u).sub ((Ranks.number hs).const_div_atTop k)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually_const_lt h] with n hn
    linarith only [hk n,hn]
  intro a ha
  obtain ⟨u,hu,h⟩ := ((eventually_mem_nhdsWithin (a := η) (s := Ioi η)).and
    ((hc.eventually_lt_const ha).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨k,hk⟩ := compare b c s t (hw.eventually_le_const hu)
  have ht := (fixed b c p hs u).add ((Ranks.number hs).const_div_atTop k)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const h] with n hn using (hk n).trans_lt hn

end
end Tidal.Tube
