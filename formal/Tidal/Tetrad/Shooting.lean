import Tidal.Tetrad.Slice
import Tidal.Tetrad.Margin
import Tidal.Transport.Residual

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

private theorem onto_of_drift {R : ℝ → ℝ} {D a z : ℝ} (hr : Continuous R)
    (hb : ∀ p, |p-a-R p| ≤ D) : ∃ p, R p = z := by
  have hd := (abs_nonneg _).trans (hb a)
  obtain ⟨p,_,hp⟩ := intermediate_value_Icc (f := R)
    (show a+z-D ≤ a+z+D by linarith only [hd]) hr.continuousOn
    (show z ∈ Icc (R (a+z-D)) (R (a+z+D)) from
      ⟨by linarith only [(abs_le.mp (hb (a+z-D))).1],
        by linarith only [(abs_le.mp (hb (a+z+D))).2]⟩)
  exact ⟨p,hp⟩

theorem selector (h : Radial s r) (hT : s.A ≤ T) (μ : Plane) (x : ℝ) :
    ∃ Q : ℝ → Plane, Continuous Q ∧ ∀ p,
      track s μ (Q p) T = x ∧ momentum s μ (Q p) T = p := by
  obtain ⟨e,_,he,_⟩ := h.finite_homeo hT
  let w (p : ℝ) : Space := ((μ,![x,p]),0)
  have hc : Continuous w := by
    refine Continuous.prodMk (Continuous.prodMk continuous_const (continuous_pi fun i => ?_))
      continuous_const
    fin_cases i
    · exact continuous_const (y := x)
    exact continuous_id
  let Q (p : ℝ) := (Transport.inverse s T (w p)).1.2
  have hQ : Continuous Q := by
    unfold Q
    rw [← he]
    exact (e.symm.continuous.comp hc).fst.snd
  have hf (p : ℝ) : track s μ (Q p) T = x ∧ momentum s μ (Q p) T = p := by
    let v := Transport.inverse s T (w p)
    have hv : ((v.1.1,evolve s v.1.1 T v.1.2) : Plane × Plane) = (μ,![x,p]) :=
      congrArg Prod.fst (h.inverse_right hT (w p))
    obtain ⟨hm,hp⟩ := Prod.mk.inj hv
    rw [hm] at hp
    exact ⟨congrFun hp 0,congrFun hp 1⟩
  exact ⟨Q,hQ,hf⟩

/-- Prescribe the final transverse momentum at a specified
position on any finite slice, leaving both charges fixed. -/
theorem shoot (h : Radial s r)
    (hT : s.A ≤ T) (μ : Plane) (x z : ℝ) :
    ∃ q, track s μ q T = x ∧ residual s μ q = z := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨Q,hQ,hf⟩ := selector h hT μ x
  let R (p : ℝ) := residual s μ (Q p)
  have hr : Continuous R := by
    have hu : Continuous (fun p => (μ,Q p)) := continuous_const.prodMk hQ
    have he := h.continuous_residual.comp hu
    exact he
  let a := Marked.pairing μ (final s r g x)
  let D := Scattering.gain (μ 0)*(exp (-T)*r.o.h (r.time T))/s.K
  have hb (p : ℝ) : |p-a-R p| ≤ D := by
    have ht := h.estimate g hT μ (Q p)
    rw [Transport.error,(hf p).1,(hf p).2,mul_comm s.K] at ht
    exact (le_div_iff₀ s.positive).mpr ht
  obtain ⟨p,hp⟩ := onto_of_drift (z := z) hr hb
  exact ⟨Q p,(hf p).1,hp⟩

end
end Tidal.Tetrad
