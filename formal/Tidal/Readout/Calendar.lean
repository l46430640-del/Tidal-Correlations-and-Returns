import Tidal.Readout.ScaleBounds

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

variable {d : ℕ → Reading}

def stamps (d : ℕ → Reading) (i : ℕ) := (d i).year
def signal (d : ℕ → Reading) (i : ℕ) := (d i).decode.phase

theorem same_years (hd : ∀ i, (d i).From (P i)) : stamps d = clock P :=
  funext fun i => (hd i).year_eq

def Times (b : Logbook A C x) (i : ℕ) (τ D : ℝ) (d : Reading) :=
  let t := d.decode.duration
  Span.Indicates (d.decode.phase+1) (b.compression i) ∧
    |t/(b.endTime-τ)-1| ≤ exp (-(D*log (b.area i))) ∧
    |t/(b.beat (i+1)-τ)-1| ≤ exp (-(D*log (b.area i)))

variable (p : Actual g b) (hr : Measured g b 1 τ L P)
    (hw : b.Within L ∨ Room (clock P) L) (hd : ∀ i, (d i).From (P i))
include p hr hw

theorem read_dates (c : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, b.Timed i (τ i) K (P i) ∧
      (Dial.fast (P i) ↔ moving b.a.o c (b.θ 0) b.start) := by
  obtain ⟨D,hD,ht⟩ := p.relative_clock c hk
  rcases hw with hw|hw
  · filter_upwards [hr,ht,hw D hD] with i hi hm hh
    obtain ⟨hτ,_,f,hf⟩ := hi
    rw [one_smul] at hf
    exact hm f _ hτ _ (.inl (hf.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr hh))))
  filter_upwards [hr,ht,(bounded p hr hw).covers hw D hD,
    b.area_top.eventually (eventually_ge_atTop 1)] with i hi hm hh ha
  obtain ⟨hτ,hl,f,hf⟩ := hi
  rw [one_smul] at hf
  exact hm f _ hτ _ (.inr (relative hl (mul_nonneg hD.le (log_nonneg ha)) hh hf))

include hd

theorem both_clocks (c : ℝ) (hk : 0 < K) :
    ∀ᶠ i in atTop, Times b i (τ i) K (d i) ∧
      ((d i).fast ↔ moving b.a.o c (b.θ 0) b.start) := by
  filter_upwards [read_dates p hr hw c hk] with i hi
  refine ⟨?_,(hd i).branch.trans hi.2⟩
  have hq := hi.1.1.range.1
  simp only [Times,(hd i).regular hq,decode hq,Five.result,sub_add_cancel]
  exact hi.1

theorem phase_eq : signal d =ᶠ[atTop] phase P := by
  filter_upwards [read_dates p hr hw 0 one_pos] with i hi
  have hq := hi.1.1.range.1
  rw [signal,(hd i).regular hq]
  exact (extracts hq).2.1

omit p hr hw hd in
theorem ahead_congr {r s : ℕ → ℝ} (h : b.Ahead r M)
    (hr : r =ᶠ[atTop] s) (hm : M =ᶠ[atTop] U) : b.Ahead s U := by
  refine ⟨⟨?_,?_⟩,h.bits.congr' ?_,h.lengths.congr' ?_,?_⟩
  · filter_upwards [h.forecasts.1,hr,hm] with i hi h₁ h₂
    rwa [← h₁,← h₂]
  · filter_upwards [h.forecasts.2,hr,hm] with i hi h₁ h₂
    rwa [← h₁,← h₂]
  · filter_upwards [hr,hm] with i h₁ h₂
    rw [h₁,h₂]
  · filter_upwards [hr,hm] with i h₁ h₂
    rw [h₁,h₂]
  filter_upwards [h.compare,hr,hm] with i hi h₁ h₂
  rwa [← h₁,← h₂]

end
end Tidal.Readout
