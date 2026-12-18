import Tidal.Science.Guard

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Instant Particle

variable {g : Weaver.Metric} {A C x : ℝ} {b : Logbook A C x}

/-- At each era use the modulus of the noisy index in the
announcing matrix or in the bit matrix. No phase correction
is made for the reported index being non-real. -/
def Axes.Meter (f : Axes b) (g : Weaver.Metric) (i : ℕ) (t z : ℝ) :=
  (∃ N, Guard.Accept (f.weyl g (b.lead i)) N t ∧ z = Tube.phaseP ‖special N‖) ∨
  (∃ N, Guard.Accept (f.weyl g (b.beat i)) N t ∧ z = Tube.phaseE ‖special N‖)

namespace Actual
variable (p : Actual g b) {M r : ℕ → ℝ}
include p

theorem metered (f : Axes b)
    (ht : Watch.Precision M) (he : ∀ᶠ i in atTop, f.Meter g i (exp (-M i)) (r i)) :
    ∀ᶠ i in atTop, b.Reported i (exp (-M i)) (r i) := by
  have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht.top)
  filter_upwards [p.guard_digit f,he,hh.eventually_le_const
    (by norm_num : (0:ℝ)<1/100)] with i hi hr hu
  obtain ⟨h₁,h₂⟩ := p.magnitudes f i
  rcases hr with ⟨N,hN,hz⟩|⟨N,hN,hz⟩
  · refine .inl ⟨_,?_,hz⟩
    rw [← h₁]
    exact (abs_norm_sub_norm_le _ _).trans (hi.1 _ (exp_pos _).le hu _ hN).2
  refine .inr ⟨_,?_,hz⟩
  rw [← h₂]
  exact (abs_norm_sub_norm_le _ _).trans (hi.2 _ (exp_pos _).le hu _ hN).2

open Watch

theorem matrix_decimal (f : Axes b)
    (hx : Watch.Typical x) (he : ∀ᶠ i in atTop, f.Meter g i (1/10^(i+1)) (r i)) :
    b.Predicts r decimal ∧
    Tendsto (fun i => common Watch.future (r i) (1/10^(i+1))/((i:ℝ)+1))
      atTop (𝓝 (log 10/h)) ∧
    Tendsto (fun i => common digit (r i) (1/10^(i+1))/((i:ℝ)+1))
      atTop (𝓝 (log 10/h)) := by
  apply b.decimal_forecast hx
  simpa only [decimal_radius] using p.metered f (r := r) decimal_precision
    (by simpa only [decimal_radius] using he)

end Actual

end
end Tidal.Letter
