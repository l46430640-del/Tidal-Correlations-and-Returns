import Tidal.Tetrad.Threshold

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

theorem margin_below (hz : z < 2) (he : ∀ᶠ i in atTop, fees i ≤ z*era r d b i) :
    Room (era r d b) fees := by
  intro K hk
  filter_upwards [he,(era_late f).eventually (eventually_ge_atTop 2),
    (era_late f).eventually (Selection.log_dominated 1 (K/(2-z)))] with i hi ht hl
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hz)] at hl
  rw [Readout.unitCost,max_eq_right ht,Readout.amount]
  linarith only [hi,hl]

include h hw hr hd

theorem ample (hz : z < 2) (he : ∀ᶠ i in atTop, fees i ≤ z*era r d b i) :
    ∃ c > 0, ∀ᶠ i in atTop, c*b.area i ≤ Readout.amount (stamps data) fees i := by
  have hh := sub_pos.mpr hz
  obtain ⟨K,_,hK⟩ := measured_floor f h hw hr hd (margin_below f hz he)
  refine ⟨(2-z)/4,by positivity,?_⟩
  filter_upwards [he,hK,b.area_top.eventually (eventually_ge_atTop (-2*r.κ)),
    (era_late f).eventually (Selection.log_dominated 1 (K/((2-z)/2)))] with i hi hu ht hl
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (half_pos hh)] at hl
  have hc : b.area i ≤ 2*era r d b i := by rw [era_eq f];linarith only [ht]
  rw [Readout.amount]
  linarith only [hl,hi,hu,mul_le_mul_of_nonneg_right hc hh.le]

open BianchiIX Entropy

theorem reserve (hz : z < 2) (he : ∀ᶠ i in atTop, fees i ≤ z*era r d b i) :
    let m := Tilt.reserve ∘ stamps data
    b.Ahead (signal data) m ∧ Tendsto (fun i => log (m i)/i) atTop (𝓝 Entropy.h) := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨R,hm,hy,hq⟩ := quoted f h hr p
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  have hc := observable f h hw hr hd (margin_below f hz he)
  have hu := allowance f h hr hd hc
  have ht := extract f h hw hr hd (.inr hc) one_pos
  have heq : Readout.phase R =ᶠ[atTop] signal data := by
    rw [hq]
    exact ht.mono fun _ hi => hi.1
  have hh := ample f h hw hr hd hz he
  dsimp only
  rw [Readout.same_years hd,← hy] at hc hu hh ⊢
  obtain ⟨h₀,h₁,h₂⟩ := Readout.truncate hu hp.left hc
  exact ⟨Readout.ahead_congr (Readout.successful_in p hp.left (scaled_ne (factor_pos s r))
    hm h₀ h₁ h₂) heq (Readout.full_reserve hu hp.left hc hh),
    (Readout.modest hu hp.left).2.1⟩

end
end Tidal.Tetrad
