import Tidal.Spike.Shift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

variable {J : ℕ → ℕ} {x : ℝ}

/-- The canonical cutoff at the nth radial zero gives every prefix. -/
theorem index (a : Train) (n : ℕ) : Timing.index a.z (a.z n) = n := by
  have ht := Turn.Orbit.sequence_atTop a.chain
  exact le_antisymm (Nat.sInf_le (show a.z n ≤ a.z n from le_rfl))
    ((zeroes a).le_iff_le.mp (Timing.reached ht _))

theorem by_prefix (hc : Timing.Chain a x J C) (ha : Controlled a C) (hx : Generic.Standard x)
    (hf : ∀ N, Law a N → frequencyAt N b c P d) :
    Tendsto (fun n => events b c P n/log (a.T n)) atTop (𝓝 d) := by
  have hl := (Polarity.area hc ha.tail hx (contains a)).limit (f := events b c P) hf
  simpa only [Function.comp_def,index,Train.T] using! hl.comp (Turn.Orbit.sequence_atTop a.chain)

theorem relative (hc : Timing.Chain a x J C) (ha : Controlled a C) (hx : Generic.Standard x)
    {e : ℝ} (he : e ≠ 0) (hf : ∀ N, Law a N → frequencyAt N b c P d)
    (hg : ∀ N, Law a N → frequencyAt N b c Q e) :
    Tendsto (fun n => events b c P n/events b c Q n) atTop (𝓝 (d/e)) := by
  apply ((by_prefix hc ha hx hf).div (by_prefix hc ha hx hg) he).congr'
  filter_upwards [a.diverges.eventually (eventually_gt_atTop 1)] with n hn
  exact div_div_div_cancel_right₀ (Real.log_pos hn).ne' _ _

end
end Tidal.Spike
