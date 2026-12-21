import Tidal.Projection.Interval

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant Letter
open Liouville Particle.Sky Tidal.Data
variable {A C x c : ℝ} {b : Logbook A C x} {s : Scale ℕ} {f : ℕ → ℝ}

theorem shift (b : Logbook A C x) (κ : ℝ) :
    ∀ᶠ i in atTop, Flux.Xi (b.area i + κ) ≤ 64*Flux.Xi (b.a.T (b.j i)) := by
  have ht := forward b.era.late
  apply Residue.ultra
  intro u hu
  filter_upwards [(b.magnify hu).area_close,
    (ht.eventually Instant.cheaper).filter_mono hu,
    (ht.eventually (eventually_gt_atTop 4)).filter_mono hu,
    (b.area_top.eventually (eventually_gt_atTop (4+2*|κ|))).filter_mono hu] with i he hh hx ha
  change |b.area i-b.a.T (b.j i)| ≤ Flux.Xi (b.a.T (b.j i)) at he
  change 2*Flux.Xi (b.a.T (b.j i)) ≤ b.a.T (b.j i) at hh
  change 4 < b.a.T (b.j i) at hx
  rw [abs_le] at he
  have hs := Instant.compare_area (Y := b.area i) hx (by linarith) (by linarith)
  have hr := Instant.compare_area (X := b.area i) (Y := b.area i+κ)
    (by linarith [abs_nonneg κ]) (by linarith [neg_le_abs κ]) (by linarith [le_abs_self κ])
  linarith only [hs,hr]

theorem late (b : Logbook A C x) (c κ : ℝ) :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ b.band i,
      |defect (b.tide t) (moving b.a.o c (b.θ 0) b.start)| ≤ exp (-(a*Flux.Xi (b.area i+κ))) := by
  obtain ⟨a,ha,h⟩ := interval b c
  refine ⟨a/64,by positivity,?_⟩
  filter_upwards [h,shift b κ] with i hi he t ht
  apply (hi t ht).trans
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he ha.le]

end
end Tidal.Projection
