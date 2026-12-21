import Tidal.Transport.Boost

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

open Particle.Sky hiding Plane
variable {m k d : ℝ} {p : ℝ → Plane}

def rayEnd (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (x m : ℝ) : Space :=
  let μ : Plane := ![0,m]
  let b := (exp r.κ*m+2)/scale s r
  ((μ,![x,b+Marked.pairing μ (final s r g x)]),0)

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem bearing (z : Space) :
    Tendsto (fun t => path s r z.1.1 z.1.2 t 0) atTop (𝓝 (r.angle ((finish s z).1.2 0))) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have he := (hw.tends g (encode s r z)).fst_nhds.snd_nhds
  rw [← (h.ends hw g z).2] at he
  exact tendsto_pi_nhds.mp he 0

/-- Every late backward light interval contains a particle ending at
its tip that covers at least half its length, for every positive second charge. -/
theorem aperture (ht : ∀ u ≥ t, small r.o u) (x : ℝ) (hm : 0 ≤ m) :
    ∃ z : Space, z.1.1 = ![0,m] ∧ (finish s z).1.2 0 = x ∧
      remaining r l t/2 ≤ x-(flow s (r.clock t) z).1.2 0 ∧
      x-(flow s (r.clock t) z).1.2 0 ≤ remaining r l t := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨z,hz⟩ := h.onto hw (rayEnd s r g x m)
  have hμ : z.1.1 = ![0,m] := by
    have he := (h.coordinates hw z).1.symm
    rw [hz] at he
    exact congrArg Prod.fst he
  have hx : (finish s z).1.2 0 = x := by rw [hz]; rfl
  have hs : 0 ≤ t := h.zero.ge.trans (ht t le_rfl).1
  have he := (h.settles z.1.1 z.1.2).2
  have hr : scale s r*residual s z.1.1 z.1.2 = exp r.κ*m+2 := by
    rw [← h.terminal hw g z,hz]
    change scale s r*((exp r.κ*m+2)/scale s r+Marked.pairing ![0,m] (final s r g x)-Marked.pairing ![0,m] (final s r g x)) = _
    rw [add_sub_cancel_right,mul_div_cancel₀ _ (scale_pos s r).ne']
  rw [hr] at he
  have hp : Particle.Flight r.o (Particle.mark r.o r.offset 0 (exp r.κ*m))
      (path s r z.1.1 z.1.2) := by
    rw [hμ]
    exact h.flight ![0,m] z.1.2
  have hv := advance ht hp (mul_nonneg (exp_pos _).le hm) he hw (h.bearing hw z)
  rw [(h.normalized hs _ _).1,hx,Reference.angle,Reference.angle,add_sub_add_left_eq_sub,
    ← mul_sub] at hv
  have hu := h.displacement hw hs z
  rw [hx,abs_sub_comm] at hu
  refine ⟨z,hμ,hx,?_,(le_abs_self _).trans hu⟩
  change (l-horizon r.o t)/exp r.κ/2 ≤ x-track s z.1.1 z.1.2 (r.clock t)
  rw [div_right_comm,div_le_iff₀ (exp_pos _),mul_comm (x-_),sub_div]
  exact hv

end Radial

end
end Tidal.Transport
