import Tidal.Advance.Reading

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data
open Instant Particle Tides Spectral Residue

namespace Logbook
variable {A C x : ℝ} (b : Logbook A C x) {M : ℕ → ℝ}

/-- Area time at the actual later event, rather than at the
intervening reference section. -/
def area (i : ℕ) := b.a.o.T (b.w.bit i)

/-- Approach the exponent two with any margin dominating the
logarithm of area time. -/
def Within (M : ℕ → ℝ) :=
  ∀ K > 0, ∀ᶠ i in atTop, M i + K*log (b.area i) ≤ 2*b.area i

theorem area_top : Tendsto b.area atTop atTop := b.era.late_time

theorem compare_area :
    ∀ᶠ i in atTop, log (b.a.T (b.j i)) ≤ 2*log (b.area i) := by
  obtain ⟨L,hL,hb⟩ := height_accuracy b.era b.chain.right
  have ht := forward b.era.late
  filter_upwards [hb,ht.eventually (eventually_gt_atTop 1),
    ht.eventually (Selection.log_dominated 1 (2*L)),
    b.area_top.eventually (eventually_ge_atTop 2)] with i hw h₀ h₁ h₂
  rw [pow_one] at h₁
  unfold current at h₀ h₁
  have ha : |b.area i-b.a.T (b.j i)| ≤ L*log (b.a.T (b.j i)) := hw.1
  rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← log_pow]
  exact log_le_log (zero_lt_one.trans h₀) (by nlinarith only [h₁,(abs_le.mp ha).1,h₂])

theorem capacity (h : b.Within M) {t : ℕ → ℝ}
    (r : Series b.a b.particle C b.d atTop b.j t) :
    ∀ᶠ i in atTop, let u := sampleAt b.a b.particle (t i)
      let q := Shadow.q b.a.r (b.j i)
      |recover (S u)-q| + |discrepancy u q| ≤ exp (-M i)/10 := by
  obtain ⟨L,hL,hb⟩ := height_accuracy b.era b.chain.right
  obtain ⟨K,hK,hr⟩ := height_accuracy r b.chain.right
  have hl := log_pos (show (1:ℝ)<10 by norm_num)
  have hd := h (2*(K+2*L)+log 10) (by positivity)
  filter_upwards [hb,hr,hd,b.compare_area,
    (tendsto_log_atTop.comp b.area_top).eventually
      (eventually_ge_atTop 1)] with i hw he hi hx h₃
  change 1 ≤ log (b.area i) at h₃
  apply he.2.trans
  have ha : |b.area i-b.a.T (b.j i)| ≤ L*log (b.a.T (b.j i)) := hw.1
  rw [show exp (-M i)/10 = exp (-M i - log 10) by
    rw [exp_sub,exp_log (by norm_num : (0:ℝ)<10)]]
  apply exp_le_exp.mpr
  linarith only [hi,(abs_le.mp ha).2,mul_le_mul_of_nonneg_left h₃ hl.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ K+2*L by positivity)]

end Logbook

end
end Tidal.Letter
