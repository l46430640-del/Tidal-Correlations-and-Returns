import Tidal.Readout.Ratio
import Tidal.Readout.Rapid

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

def amount_of (d : ℕ → Reading) (L : ℕ → ℝ) (i : ℕ) : ℝ :=
  if (d i).fast then choose (stamps d) L i else limit (stamps d) L i

def scale_of (d : ℕ → Reading) (L : ℕ → ℝ) (i : ℕ) : ℝ :=
  if (d i).fast then amount (stamps d) L i else headroom (stamps d) L i

theorem with_units (p : Actual g b) (hx : Watch.Typical x) (ha : a ≠ 0)
    (hr : Measured g b a τ L P) (h : Room (stamps d) L) (hs : stamps d = clock P)
    (he : phase P =ᶠ[atTop] signal d)
    (ht : ∀ᶠ i in atTop, (d i).fast ↔ moving b.a.o c (b.θ 0) b.start) :
    Watch.Precision (amount_of d L) ∧ b.Ahead (signal d) (amount_of d L) ∧
      Tendsto (fun i => amount_of d L i/scale_of d L i) atTop (𝓝 1) := by
  have hr' := h
  rw [hs] at hr'
  have hy := bounded_in p ha hr hr'
  have transfer {M : ℕ → ℝ} (hm : Watch.Precision M) (e : M =ᶠ[atTop] amount_of d L) :
      Watch.Precision (amount_of d L) :=
    ⟨hm.top.congr' e,hm.growth.congr' (e.mono fun _ hi => by dsimp;rw [hi])⟩
  by_cases hm : moving b.a.o c (b.θ 0) b.start
  · have eq : choose (clock P) L =ᶠ[atTop] amount_of d L := by
      filter_upwards [ht] with i hi
      rw [amount_of,if_pos (hi.mpr hm),hs]
    have hv := automatic p hx hm ha hr (.inl hr')
    refine ⟨transfer (sufficient_precision hy hr') eq,ahead_congr hv.ahead he eq,
      (adaptive hr' one_pos).2.congr' ?_⟩
    filter_upwards [ht,eq] with i hi hh
    rw [hh,scale_of,if_pos (hi.mpr hm),hs]
  have eq : limit (clock P) L =ᶠ[atTop] amount_of d L := by
    filter_upwards [ht] with i hi
    rw [amount_of,if_neg (mt hi.mp hm),hs]
  obtain ⟨h₀,h₁,h₂⟩ := truncate hy hx hr'
  refine ⟨transfer h₀ eq,ahead_congr (successful_in p hx ha hr h₀ h₁ h₂) he eq,
    (limit_ratio hy hr').congr' ?_⟩
  filter_upwards [ht,eq] with i hi hh
  rw [hh,scale_of,if_neg (mt hi.mp hm),hs]

variable (p : Actual g b) (hx : Watch.Typical x) (hr : Measured g b 1 τ L P)
    (hd : ∀ i, (d i).From (P i)) (h : Room (stamps d) L)
include p hx hr hd h

theorem directions :
    Watch.Precision (amount_of d L) ∧ b.Ahead (signal d) (amount_of d L) ∧
      Tendsto (fun i => amount_of d L i/scale_of d L i) atTop (𝓝 1) := by
  let c : ℝ := 0
  have hr' := h
  rw [same_years hd] at hr'
  have he := (phase_eq p hr (.inr hr') hd).symm
  have ht := both_clocks p hr (.inr hr') hd c one_pos
  exact with_units p hx one_ne_zero hr h (same_years hd) he (ht.mono fun _ hi => hi.2)

/-- From each matrix retain only five real numbers and the observer's
error quote. The chosen time, triad, rate of noise and branch need
not be supplied to the rule. -/
theorem simultaneous (c : ℝ) :
    (∀ D > 0, ∀ᶠ i in atTop, Times b i (τ i) D (d i) ∧
      ((d i).fast ↔ moving b.a.o c (b.θ 0) b.start)) ∧
    b.Ahead (signal d) (amount_of d L) ∧
    Tendsto (fun i => common Watch.future (signal d i) (exp (-amount_of d L i))/scale_of d L i)
      atTop (𝓝 (1/Entropy.h)) ∧
    Tendsto (fun i => common digit (signal d i) (exp (-amount_of d L i))/scale_of d L i)
      atTop (𝓝 (1/Entropy.h)) := by
  obtain ⟨hm,he,hr'⟩ := directions p hx hr hd h
  rw [same_years hd] at h
  refine ⟨fun _ hD => both_clocks p hr (.inr h) hd c hD,he,?_,?_⟩
  · exact factor (V := fun i => common Watch.future (signal d i) (exp (-amount_of d L i)))
      hm.top he.bits hr'
  exact factor (V := fun i => common digit (signal d i) (exp (-amount_of d L i)))
    hm.top he.lengths hr'

end
end Tidal.Readout
