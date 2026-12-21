import Tidal.Tetrad.Scale
import Tidal.Replica.Proper
import Tidal.Generic.Time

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

open Shadow Pulse Generic
variable {a : Train} {d C L u : ℝ}

/-- Proper time in a radial chart starting at a late zero. -/
def age (a : Train) (θ : ℝ) := Particle.proper a.o (fun _ => θ) (fun _ => Rest.still)
def image (a : Train) (θ : ℝ) := Instant.matrix a.o (fun _ => θ) (fun _ => Rest.still)

namespace Normal
variable (h : Replica.Normal s r x) (f : Later r.o a.o d)
include f

theorem rate (ht : 0 ≤ t) (hp : Copy s r (t+d) x) :
    ∃ y, HasDerivAt (fun w => elapsedAt s r x (w+d)) y t ∧
      HasDerivAt (age a (r.angle x)) y t := by
  refine ⟨_,hp.elapsed.comp_add_const t d,?_⟩
  have he := (Rest.normal_clock f.start (r.angle x)).deriv t ht
  rw [Particle.rate,f.lapse ht] at he
  simpa only [age,Rest.still,div_one] using he

theorem observe (ht : 0 ≤ t) (hp : Copy s r (t+d) x)
    (he : Ortho e) (hv : e .O = Rest.still.atAxis) :
    Related (r.units s) (image a (r.angle x) t) (s.rest (r.site (t+d) x) e) := by
  rw [image,Instant.matrix,f.pose ht,f.lapse ht]
  exact Tetrad.observe hp ((Rest.normal_clock f.start (r.angle x)).unit _ ht) he hv

include h

theorem later :
    ∀ᶠ t in atTop, Copy s r (t+d) x ∧ ∀ u ≥ t,
      elapsedAt s r x (u+d)-elapsedAt s r x (t+d) =
        age a (r.angle x) u-age a (r.angle x) t := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (max 0 (z-d))] with t ht
  obtain ⟨ht,hz'⟩ := max_le_iff.mp ht
  have hh (y : ℝ) (hy : t ≤ y) := rate f (ht.trans hy) (hz (y+d) (by linarith only [hy,hz']))
  refine ⟨hz _ (by linarith only [hz']),fun u hu => ?_⟩
  exact le_antisymm (deriv_compare (f := fun w => elapsedAt s r x (w+d)) hu fun v hv => by
    obtain ⟨y,hf,hg⟩ := hh v hv.1
    exact ⟨y,y,hf,hg,le_rfl⟩)
    (deriv_compare (g := fun w => elapsedAt s r x (w+d)) hu fun v hv => by
      obtain ⟨y,hf,hg⟩ := hh v hv.1
      exact ⟨y,y,hg,hf,le_rfl⟩)

theorem left :
    ∀ᶠ t in atTop, Copy s r (t+d) x ∧
      Replica.left s x (r.clock (t+d)) =
        Duration.left a.o (fun _ => r.angle x) (fun _ => Rest.still) t/r.units s ∧
      ∀ u ≥ t, Replica.elapsed s x (r.clock (u+d))-Replica.elapsed s x (r.clock (t+d)) =
        (age a (r.angle x) u-age a (r.angle x) t)/r.units s := by
  filter_upwards [later h f] with t ht
  have he {u : ℝ} (hu : t ≤ u) : Replica.elapsed s x (r.clock (u+d))-
      Replica.elapsed s x (r.clock (t+d)) =
        (age a (r.angle x) u-age a (r.angle x) t)/r.units s := by
    rw [← ht.2 _ hu,elapsedAt,elapsedAt,← mul_sub,mul_div_cancel_left₀ _ (r.positive s).ne']
  refine ⟨ht.1,?_,fun _ hu => he hu⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((h.lifetime.1.comp (r.late.comp (tendsto_atTop_add_const_right atTop d tendsto_id))).sub_const _)
    ((((Rest.normal_clock f.start (r.angle x)).ends).sub_const _).div_const (r.units s))
    ((eventually_ge_atTop t).mono fun _ hu => he hu)

end Normal

end
end Tidal.Tetrad
