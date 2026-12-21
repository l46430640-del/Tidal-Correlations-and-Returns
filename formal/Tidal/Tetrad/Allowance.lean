import Tidal.Tetrad.Quote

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

include f

theorem era_late : Tendsto (era r d b) atTop atTop :=
  (tendsto_atTop_add_const_right _ r.κ b.area_top).congr fun i => (era_eq f i).symm

theorem margin_iff : Room (era r d b) fees ↔ b.Within fees := by
  have he := b.area_top.eventually (shift_log r.κ)
  have hz := (tendsto_log_atTop.comp b.area_top).eventually (eventually_ge_atTop (2*|r.κ|))
  constructor
  · intro hp K hk
    filter_upwards [hp (2*(K+1)) (by positivity),he,hz] with i hi ht hu
    rw [Readout.amount,Readout.unitCost,era_eq f,max_eq_right ht.2.1] at hi
    change 2*|r.κ| ≤ log (b.area i) at hu
    linarith only [hi,hu,mul_le_mul_of_nonneg_left ht.2.2.2 (add_pos hk one_pos).le,le_abs_self r.κ]
  intro hp K hk
  filter_upwards [hp (2*K+1) (by positivity),he,hz] with i hi ht hu
  rw [Readout.amount,Readout.unitCost,era_eq f,max_eq_right ht.2.1]
  change 2*|r.κ| ≤ log (b.area i) at hu
  linarith only [hi,hu,mul_le_mul_of_nonneg_left ht.2.2.1 hk.le,neg_le_abs r.κ]

include h hr hd

theorem allowance (hc : Room (stamps data) fees) : Bounded b (stamps data) := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hy,_⟩ := quoted f h hr p
  rw [Readout.same_years hd,← hy] at hc ⊢
  exact Readout.bounded_in p (scaled_ne (factor_pos s r)) hm hc

theorem permitted (hc : b.Within fees ∨ Room (stamps data) fees) (hK : 0 < K) :
    ∀ᶠ i in atTop, ∃ e, Attached s μ q (dates i) e ∧
      sufficient (reading s μ q (dates i) e) (reports i) (era r d b i) (K*log (era r d b i)) := by
  rcases hc with hc|hc
  · filter_upwards [hr,(margin_iff f).mpr hc K hK,(era_late f).eventually
      (eventually_ge_atTop 2)] with i hi hm ht
    obtain ⟨_,_,e,he,h₁⟩ := hi
    rw [Readout.amount,Readout.unitCost,max_eq_right ht] at hm
    exact ⟨e,he,.inl (h₁.trans (exp_le_exp.mpr (by linarith only [hm])))⟩
  have hy := allowance f h hr hd hc
  filter_upwards [hr,hy.covers hc (2*K) (by positivity),
    b.area_top.eventually (shift_log r.κ)] with i hi hm ht
  obtain ⟨_,hl,e,he,h₁⟩ := hi
  rw [Readout.same_years hd] at hm
  rw [era_eq f]
  refine ⟨e,he,.inr (Readout.relative hl (mul_nonneg hK.le
    (log_nonneg (one_lt_two.le.trans ht.2.1))) ?_ h₁)⟩
  change _ ≤ Readout.amount (Readout.clock reports) fees i
  linarith only [hm,mul_le_mul_of_nonneg_left ht.2.2.1 hK.le]

end
end Tidal.Tetrad
