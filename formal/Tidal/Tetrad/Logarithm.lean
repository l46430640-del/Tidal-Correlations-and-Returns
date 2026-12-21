import Tidal.Tetrad.Reserve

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

variable {n : ℕ}
include f h hw hr hd

theorem guard_digit (hf : Fast s μ q) :
    ∃ K > 0, ∀ {m : ℕ → ℝ}, Watch.Precision m →
      (∀ᶠ i in atTop, Readout.Allows K (m i) (fees i) (stamps data i)) →
      b.Ahead (signal data) m := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  obtain ⟨R,hm,hy,hq⟩ := quoted f h hr p
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨K,hk,hK⟩ := Readout.checked p hp.left (hc.mpr hf) (scaled_ne (factor_pos s r))
  obtain ⟨J,hj,hJ⟩ := instrument f h hw one_pos
  have hl := Readout.positive hk
  refine ⟨Readout.loss K+(4*J+1),by positivity,fun {m} hx he => ?_⟩
  rw [Readout.same_years hd,← hy] at he
  have hu : ∀ᶠ i in atTop, Readout.Allows (Readout.loss K) (m i) (fees i)
      (Readout.clock R i) := by
    filter_upwards [he] with i hi
    unfold Readout.Allows at hi ⊢
    linarith only [hi,mul_pos (by positivity : 0 < 4*J+1)
      (show 0 < log (max 2 (Readout.clock R i)) from Readout.unit_pos _)]
  obtain ⟨hcert,ha⟩ := hK hm hx hu
  refine Readout.ahead_congr ha ?_ .rfl
  have ht := hcert.close.range
  rw [hy] at he ht
  rw [hq]
  filter_upwards [he,ht,hr,hJ,hx.top.eventually (eventually_ge_atTop 0),
    b.area_top.eventually (shift_log r.κ)] with i hi hc hh ht' hp ha'
  obtain ⟨hT,hL,e,hE,hN⟩ := hh
  have hm' : J*log (b.area i+r.κ)+log 2 ≤ 2*Cost.area (reports i)-fees i := by
    change _ ≤ 2*Readout.clock reports i-fees i
    change m i + fees i + _ * Readout.unitCost (Readout.clock reports i) ≤ _ at hi
    have hb : log 2 ≤ Readout.unitCost (Readout.clock reports i) := log_le_log two_pos (le_max_left ..)
    linarith only [hi,hp,mul_pos hl (Readout.unit_pos (Readout.clock reports i)),
      hb,
      mul_le_mul_of_nonneg_left (show log (b.area i+r.κ) ≤
        4*Readout.unitCost (Readout.clock reports i) by linarith only [hc.1,ha'.2.2.1]) hj.le]
  have hn := Readout.relative hL (mul_nonneg hj.le
    (log_nonneg (one_lt_two.le.trans ha'.2.1))) hm' hN
  rw [← era_eq f] at hn
  have hq' := (ht' _ hT e hE _ (.inr hn)).width.range.1
  rw [Readout.signal,(hd i).regular hq']
  exact (Readout.extracts hq').2.1.symm

end
end Tidal.Tetrad
