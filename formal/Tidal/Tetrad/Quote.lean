import Tidal.Tetrad.Instrument
import Tidal.Readout.Any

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

def Quoted (s : Model) (r : Reference) (μ q : Plane) (d : ℝ) (b : Logbook A C y)
    (dates fees : ℕ → ℝ) (reports : ℕ → Mat) :=
  ∀ᶠ i in atTop, dates i ∈ band r d b i ∧ 0 ≤ fees i ∧ ∃ e, Attached s μ q (dates i) e ∧
    Optics.weight (reading s μ q (dates i) e-reports i) ≤ exp (fees i)

def ages (r : Reference) (d : ℝ) (b : Logbook A C y) (dates : ℕ → ℝ) :=
  fun i => b.age (epoch r d (dates i))

theorem Related.unit_report (hr : Related K M N) (P : Mat) :
    ∃ Q, Optics.weight ((K:ℂ)^2 • M-Q) = Optics.weight (N-P) ∧
      Cost.area Q = Cost.area P ∧ Tilt.phase Q = Tilt.phase P := by
  obtain ⟨_,e,U,he,hu,rfl⟩ := hr
  obtain ⟨Q,rfl⟩ := Precision.surj (e := e) hu P
  have hs : Related 1 Q (Precision.reframe e U Q) :=
    ⟨one_pos,e,U,he,hu,by simp only [Complex.ofReal_one,one_pow,one_smul];rfl⟩
  refine ⟨Q,?_,?_,hs.phase.symm⟩
  · simp only [Optics.weight,Precision.reframe,rotate,← map_sub,← sub_mul,← mul_sub,
      Gauge.unmapped,Gauge.power_eq hu]
  rw [Cost.area,Cost.area,hs.clearance,one_pow,one_mul]

variable (hr : Quoted s r μ q d b dates fees reports)
include f h hr

theorem quoted (p : Actual g b) :
    ∃ R, Readout.Measured g b ((factor s r:ℂ)^2) (ages r d b dates) fees R ∧
      Readout.clock R = Readout.clock reports ∧ Readout.phase R = Readout.phase reports := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp hr
  have hx (i : ℕ) : ∃ Q, Cost.area Q = Cost.area (reports i) ∧
      Tilt.phase Q = Tilt.phase (reports i) ∧ (j ≤ i →
      Optics.weight ((factor s r:ℂ)^2 • b.tide (epoch r d (dates i))-Q) ≤ exp (fees i)) := by
    by_cases hi : j ≤ i
    · obtain ⟨ht,_,e,he,hh⟩ := hj i hi
      obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
      rw [← hT] at he
      have hm := matrix f h (b.dated hu) he
      rw [hT] at hm
      obtain ⟨Q,hq,hy,hz⟩ := hm.unit_report (reports i)
      exact ⟨Q,hy,hz,fun _ => hq.trans_le hh⟩
    exact ⟨reports i,rfl,rfl,fun hu => (hi hu).elim⟩
  choose R hR using hx
  refine ⟨R,?_,funext fun i => (hR i).1,funext fun i => (hR i).2.1⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  have hh := hj i hi
  have ht := ((band_iff h f.starts.time).mp hh.1).1
  refine ⟨in_band ht,hh.2.1,Axes.standard b,?_⟩
  rw [ages,weyl p (b.dated ht)]
  exact (hR i).2.2 hi

end
end Tidal.Tetrad
