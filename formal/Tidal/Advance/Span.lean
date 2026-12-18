import Tidal.Advance.Fraction

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

open Watch

variable {A C x c : ℝ} {b : Logbook A C x} {g : Weaver.Metric} {M r : ℕ → ℝ}

namespace Logbook

def Span (b : Logbook A C x) (r : ℕ → ℝ) (d k : ℝ) :=
  ∀ᶠ a in atTop, let ε := exp (-(d*b.area a))
    let n := ⌊k*b.area a⌋₊
    (input (r a) ε).Nonempty ∧ ∀ z ∈ input (r a) ε, ∀ i < n,
      Watch.future z i = b.word (a+(i+1)) ∧ digit z i = b.length (a+i)

theorem Ahead.span {d k : ℝ} (ha : b.Ahead r (fun i => d*b.area i))
    (hd : 0 < d) (hu : k*h < d) : b.Span r d k := by
  have ht : k/d < 1/h := by rwa [div_lt_div_iff₀ hd hpos,one_mul]
  filter_upwards [ha.forecasts.1,ha.forecasts.2,ha.bits.eventually_const_lt ht,ha.lengths.eventually_const_lt ht,
    b.era.late_time.eventually (eventually_gt_atTop 0)] with a h₁ h₂ h₃ h₄ h₅
  have hp : 0 < b.area a := h₅
  have hle {j : ℕ} (hl : k/d < j/(d*b.area a)) : ⌊k*b.area a⌋₊ ≤ j := by
    rw [lt_div_iff₀ (by positivity),← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hl
    exact Nat.floor_le_floor hl.le |>.trans (by simp)
  obtain ⟨z,hz,_⟩ := h₁.1
  refine ⟨⟨z,hz⟩,fun y hy i hi => ⟨?_,?_⟩⟩
  · exact h₁.2 y hy i (hi.trans_le (hle h₃))
  exact h₂.2 y hy i (hi.trans_le (hle h₄))

end Logbook

theorem Actual.exact_ahead (p : Actual g b) (f : Axes b) {k : ℝ} (hx : Watch.Typical x)
    (hk : 0 < k) (hu : k < 2/h)
    (hr : ∀ a, r a = ratio (f.weyl g (b.lead a))-1 ∨ r a = ratio (f.weyl g (b.beat a))-1) :
    ∃ d ∈ Ioo (0:ℝ) 2, b.Span r d k := by
  obtain ⟨d,hd,hu⟩ := exists_between ((lt_div_iff₀ hpos).mp hu)
  have hd' := (mul_pos hk hpos).trans hd
  refine ⟨d,⟨hd',hu⟩,Logbook.Ahead.span (p.ahead f hx (b.proportion hd') (b.within hu)
    (.of_forall fun i => ?_)) hd' hd⟩
  right; right
  rcases hr i with h|h
  · left; rw [h,sub_self,abs_zero]; exact (exp_pos _).le
  right; rw [h,sub_self,abs_zero]; exact (exp_pos _).le

end
end Tidal.Letter
