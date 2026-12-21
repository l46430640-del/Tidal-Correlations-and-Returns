import Tidal.Spike.Distribution
import Tidal.Spike.Prefix

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

variable {J : ℕ → ℕ} {x : ℝ}

def empirical (r : ℕ → ℝ) (b c : Bool) (P : ℕ → Prop) (d : ℝ) :=
  Tendsto (fun n => events b c P n/events b c (endAt r) n) atTop (𝓝 d)

theorem distribution (hc : Timing.Chain a x J C) (ha : Controlled a C) (hx : Generic.Standard x)
    (h : Precise a r) (b c : Bool) :
    (∀ v : ℝ, 1 ≤ v → v ≤ 3 →
      empirical r b c (fun i => endAt r i ∧ r i < v) (log v/log 3)) ∧
    (∀ v : ℝ, 1 ≤ v → empirical r b c (begins r v) (log (3*v/(v+2))/log 3)) ∧
    (∀ n : ℕ, 0 < n → empirical r b c (length r (n-1)) (probability n)) := by
  have hr : ∀ N, Law a N → frequencyAt N b c (endAt r) (half 3) :=
    fun _ hN => finish_rate hN h b c
  refine ⟨fun v hv hu => ?_,fun v hv => ?_,fun n hn => ?_⟩
  · have he : log v/log 3 = half v/half 3 := by
      have := Real.log_pos (by norm_num : (1:ℝ)<3)
      unfold half
      field_simp
    rw [he]
    exact relative hc ha hx positive.ne' (fun _ law => last_rate law h b c hv hu) hr
  · rw [← normalized hv]
    exact relative hc ha hx positive.ne' (fun _ law => starts law h ha b c hv) hr
  cases n with
  | zero => omega
  | succ n =>
    rw [← weight]
    exact relative hc ha hx positive.ne' (fun _ law => length_rate law h ha b c n) hr

theorem heinzle_uggla (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hx : Generic.Standard x) (L : Bool → ℝ) (c : Bool) (n : ℕ) (hn : 0 < n) :
    empirical (readout a L) (first a) c (length (readout a L) (n-1)) (probability n) :=
  (distribution hc ha hx (measured ha L) (first a) c).2.2 n hn

theorem era_rate (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hx : Generic.Standard x) (hz : a.o.a = 0) (hs : a.o.s 0 = 0)
    {τ θ L : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hθ : Pole c θ) :
    Frequency (measuredAt a θ L (Ico 1 3))
      (fun t => log (log (τ/Duration.left a.o (fun _ => θ) (fun _ => Poles.normal) t)))
      (3*log 3/π^2) := by
  simpa only [log_one,sub_zero] using
    (clocks ha hc hx hz hs hτ hL hθ (u := 1) le_rfl (by norm_num : (1:ℝ) ≤ 3)
      Ioo_subset_Ico_self Ico_subset_Icc_self).2

end
end Tidal.Spike
