import Tidal.Tetrad.Calendar
import Tidal.Plateau.Guard
import Tidal.Critical.Physical
import Tidal.Guard.Maximum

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

theorem vacuum (s : Model) (p : Weaver.Point) (he : Ortho e) :
    Precision.Tide (s.rest p e) := by
  have h₀ : Matrix.trace (s.physical p) = 0 := by
    rw [s.physical_eq,Matrix.trace_smul]
    have h₁ : Matrix.trace (Matrix.of (Tidal.Frame.W (s.jet p).u (s.jet p).b).entry) = 0 := by
      simpa [Matrix.trace,Fin.sum_univ_succ,Sym.entry,add_assoc] using
        (s.equations p).toConstraints.trace
    rw [h₁,smul_zero]
  constructor
  · rw [s.transform p he,RingHom.mapMatrix_apply,← Matrix.transpose_map,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.transpose_mul,s.symmetric,Matrix.mul_assoc]
  rw [s.transform p he,Gauge.trace,Matrix.trace_mul_cycle,Gauge.orthogonal he,one_mul,h₀,map_zero]

theorem Related.moments (hr : Related K M N) (ha : Guard.Moments M) : Guard.Moments N := by
  obtain ⟨_,e,U,_,hu,rfl⟩ := hr
  exact (ha.scale _).triad hu e

structure Stable (M : Mat) : Prop where
  size : 1 < ‖special M‖
  guard : Guard.Protects M
  threshold : ∃ V t, Critical.Ray M V t
  peak : 6000000 ≤ ‖special M‖ → ∀ ρ ∈ Ioo (0:ℝ) 1, ∀ D : Guard.Reports,
    ∃ N, D.Worst M N ρ ∧
      |‖special N-special M‖/(Guard.gain ρ*‖special M‖)-1| ≤ 100*(6/‖special M‖)^(1/3:ℝ)

include f h

/-- The entire sampling interval is on the nonsingular side of the
threshold theorem, without a restriction to the real cuts. -/
theorem stability :
    ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e → Stable (reading s μ q T e) := by
  obtain ⟨_,_,hr⟩ := b.entire
  filter_upwards [hr] with i hi T ht e he
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  obtain ⟨hb,hh,_⟩ := hi _ hu
  have ht' := b.dated hu
  have hv := vacuum s (T,FreeFall.track s μ q T) he.1
  rw [← hT] at he
  have hm := matrix f h ht' he
  rw [hT] at hm
  have hM := hm.moments hb
  have ha : 1 < ‖special (reading s μ q T e)‖ := by
    rw [hm.parts.2.2,f.matrix ht',← show Generic.index r.o (angle s r μ q) (velocity s r μ q) (epoch r d T+d) =
      special (Instant.matrix r.o (angle s r μ q) (velocity s r μ q) (epoch r d T+d)) from rfl,f.sample ht']
    exact hh
  exact ⟨ha,Guard.protects hM.1 ha.le,Critical.regular hv ha,fun h₁ _ h₂ D => hM.maximum hv D h₁ h₂⟩

end
end Tidal.Tetrad
