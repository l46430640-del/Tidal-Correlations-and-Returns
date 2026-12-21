import Tidal.Trim.Visible

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Trim
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real Deviation Watch Crossover
open scoped Classical
variable {x : ℝ} {j k : ℕ} {n : ℝ → ℕ} {F : ℝ → ℝ}

variable {P M : ℝ → ℕ} {b : ℕ} {A : ℝ → ℝ}

structure Result (A : ℝ → ℝ) (P M : ℝ → ℕ) : Prop where
  limit : Tendsto (fun t => ((P t:ℝ)-M t)/scale (A t)) atTop (𝓝 strength)
  lower : ∀ c < strength, ∀ᶠ t in atTop, c < P t/scale (A t)
  near : ∀ c > strength, ∃ᶠ t in atTop, P t/scale (A t) < c
  high : ∀ C : ℝ, ∃ᶠ t in atTop, C < P t/scale (A t)

structure Census (x : ℝ) (b : ℕ) (n P : ℝ → ℕ) : Prop where
  rate : Rate n
  stop : ∀ᶠ t in atTop, b+amount (digit x) (n t) ≤ P t ∧
    P t ≤ b+amount (digit x) (n t+1)

theorem Census.counts (hf : Census x b n P) : Counts x (fun s => P s) := by
  refine ⟨n,b,hf.rate,?_⟩
  filter_upwards [hf.stop] with s hs
  rw [← amount_eq,← amount_eq]
  exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (by omega)),
    by exact_mod_cast (show P s ≤ amount (digit x) (n s+1)+b by omega)⟩

theorem Census.trim (hf : Census x b n P) (hx : Stable x) :
    Tendsto (fun s => ((P s:ℝ)-longest (digit x) b (P s) (n s))/scale s)
      atTop (𝓝 strength) := by
  have hu := (hf.rate.succ.normal (F := rest x) hx).add (scale_top.const_div_atTop (b:ℝ))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hf.rate.normal (F := rest x) hx) hu
  · filter_upwards [hf.stop,eventually_gt_atTop 1] with s hs hl
    exact div_le_div_of_nonneg_right (visible hs.1 hs.2).2.1 (scale_pos hl).le
  filter_upwards [hf.stop,eventually_gt_atTop 1] with s hs hl
  rw [← add_div]
  exact div_le_div_of_nonneg_right (visible hs.1 hs.2).2.2 (scale_pos hl).le

theorem Census.law (hf : Census x b n P) (hx : Stable x) (hu : Unlimited x) :
    Result id P (fun s => longest (digit x) b (P s) (n s)) := by
  obtain ⟨hl,hm⟩ := hx.lower hf.counts
  refine ⟨hf.trim hx,hl,hm,fun C => ?_⟩
  apply (hf.counts.burst hu C).mp
  filter_upwards [eventually_gt_atTop 1] with s hs h
  exact (lt_div_iff₀ (scale_pos hs)).mpr h

/-- The largest visible era can be replaced by any asymptotically
equivalent deletion on the scale of the count law. -/
theorem Result.deletion (hr : Result A P M) (L : ℝ → ℕ) :
    Tendsto (fun t => ((P t:ℝ)-L t)/scale (A t)) atTop (𝓝 strength) ↔
    Tendsto (fun t => ((M t:ℝ)-L t)/scale (A t)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hs := h.sub hr.limit
    rw [sub_self] at hs
    exact hs.congr fun t => by rw [← sub_div]; ring
  intro h
  have hs := hr.limit.add h
  rw [add_zero] at hs
  exact hs.congr fun t => by rw [← add_div]; ring

theorem Result.change {B : ℝ → ℝ} (hr : Result id P M)
    (ha : Tendsto A atTop atTop) (hb : Tendsto B atTop atTop)
    (he : ∀ᶠ s in atTop, A (B s) = s) :
    Result A (P ∘ A) (M ∘ A) := by
  refine ⟨hr.limit.comp ha,fun _ hc => ha.eventually (hr.lower _ hc),fun c hc => ?_,fun C => ?_⟩
  · apply hb.frequently
    apply (hr.near c hc).mp
    filter_upwards [he] with s hs h
    simpa only [Function.comp_apply,hs,id] using h
  apply hb.frequently
  apply (hr.high C).mp
  filter_upwards [he] with s hs h
  simpa only [Function.comp_apply,hs,id] using h

end
end Tidal.Trim
