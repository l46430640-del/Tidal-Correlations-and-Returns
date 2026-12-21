import Tidal.Tetrad.Adaptive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

open Letter
variable {g : Weaver.Metric} {W P : Mat} {σ D ε c : ℝ}

open Optics

variable {τ z σ₀ : ℝ}
variable (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b)

variable (h : Radial s r) (hw : Optical.Travel r.o l)

variable {dates fees precision : ℕ → ℝ} {data : ℕ → Readout.Reading} {reports adjusted : ℕ → Mat}

variable (hr : Quoted s r μ q d b dates fees reports)
  (hd : ∀ i, (data i).From (reports i))
open Readout (Room Bounded amount_of scale_of stamps signal)

theorem lower_reading {Y : ℝ} (he : Optics.weight (M-N) ≤ exp L)
    (hh : exp Y ≤ Cost.clearance M) (hl : L+log 2 ≤ Y) : Y-log 2 ≤ 2*Cost.area N := by
  have hp : exp L * 2 ≤ exp Y := by
    rw [← exp_log two_pos,← exp_add]
    exact exp_le_exp.mpr hl
  have hc : exp Y/2 ≤ Cost.clearance N := by
    linarith only [hp,hh,(abs_le.mp ((Cost.lipschitz M N).trans he)).2]
  have ht := log_le_log (half_pos (exp_pos Y)) hc
  rw [log_div (exp_pos _).ne' two_ne_zero,log_exp] at ht
  rwa [Cost.area,mul_div_cancel₀ _ two_ne_zero]

include f h hw

theorem floor :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
      exp (2*era r d b i-K*log (era r d b i)) < Cost.clearance (reading s μ q T e) := by
  obtain ⟨K,hk,hh⟩ := instrument f h hw one_pos
  refine ⟨K,hk,?_⟩
  filter_upwards [hh] with i hi T ht e he
  obtain ⟨N,_,hn,hd,_⟩ := Cost.nearest (reading s μ q T e)
  apply lt_of_not_ge
  intro hu
  have hx := hi T ht e he N (.inl (hd.trans_le hu))
  have hr := shape_regular N hx.width.range.1
  apply hr
  rw [Precision.invariant] at hn
  simp [special,hn]

include hr hd

theorem measured_floor (hc : Room (era r d b) fees) :
    ∃ K > 0, ∀ᶠ i in atTop, 2*era r d b i-K*log (era r d b i) ≤ 2*stamps data i := by
  obtain ⟨K,hk,he⟩ := floor f h hw
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [he,hr,hc (K+1) (by positivity),
    (era_late f).eventually (eventually_ge_atTop 2)] with i hi hh hl ht
  obtain ⟨hu,_,e,ho,hp⟩ := hh
  rw [Readout.unitCost,Readout.amount,max_eq_right ht] at hl
  have hg := log_le_log two_pos ht
  have hx := lower_reading hp (hi _ hu e ho).le (by linarith only [hg,hl])
  rw [Readout.stamps,(hd i).year_eq]
  linarith only [hx,hg]

end
end Tidal.Tetrad
