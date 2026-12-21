import Tidal.Transport.Gauge
import Tidal.Optical.Travel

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

def residual (s : Model) (μ q : Plane) := limUnder atTop (kinetic s μ q)

def error (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (μ q : Plane) (T : ℝ) :=
  momentum s μ q T - Marked.pairing μ (final s r g (track s μ q T)) - residual s μ q

namespace Radial
variable (h : Radial s r)
include h

theorem transfer {a : ℝ}
    (hp : Tendsto (fun t => path s r μ q t 1) atTop (𝓝 a)) :
    Tendsto (kinetic s μ q) atTop (𝓝 (residual s μ q)) ∧ a = scale s r*residual s μ q := by
  have hs := scale_pos s r
  have he : Tendsto (kinetic s μ q) atTop (𝓝 (a/scale s r)) := by
    apply h.tend
    apply (hp.div_const _).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [(h.normalized ht _ _).2,mul_div_cancel_left₀ _ hs.ne']
    rfl
  rw [residual,he.limUnder_eq,mul_div_cancel₀ _ hs.ne']
  exact ⟨he,rfl⟩

theorem settles (μ q : Plane) : Tendsto (kinetic s μ q) atTop (𝓝 (residual s μ q)) ∧
    Tendsto (fun t => path s r μ q t 1) atTop (𝓝 (scale s r*residual s μ q)) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨a,hp,_⟩ := g.settles (h.flight μ q)
  exact ⟨(h.transfer hp).1,(h.transfer hp).2 ▸ hp⟩

theorem relative (g : FinalGauge r.o r.offset) (ht : 0 ≤ t) (μ q : Plane) :
    g.transverse (μ 0) (exp r.κ*μ 1) (path s r μ q) t - scale s r*residual s μ q =
      scale s r*error s r g μ q (r.clock t) := by
  rw [g.canonical,h.canonical ht,(h.normalized ht _ _).1]
  simp only [error,shift,Marked.pairing,final,Matrix.cons_val]
  have := s.positive
  unfold scale
  field_simp
  ring

/-- The limiting connection is sampled where the particle is now.
The right hand side is uniform in both the boost and the second charge. -/
theorem estimate (g : FinalGauge r.o r.offset) (hT : s.A ≤ T) (μ q : Plane) :
    s.K*|error s r g μ q T| ≤ gain (μ 0)*(exp (-T)*r.o.h (r.time T)) := by
  obtain ⟨a,hp,he⟩ := g.settles (h.flight μ q)
  have ht := h.nonneg T
  have hi := he _ ht
  rw [(h.transfer hp).2,h.relative g ht,abs_mul,abs_of_pos (scale_pos s r),
    ← (h.copy ht 0).area,Model.R,Reference.site,h.earlier hT,scale] at hi
  apply le_of_mul_le_mul_right _ (exp_pos r.κ)
  convert! hi using 1 <;> ring

theorem slope (hw : Optical.Travel r.o l) (μ q : Plane) :
    Tendsto (fun T => s.K*(kinetic s μ q T-residual s μ q)/(2*r.o.n (r.time T))) atTop
      (𝓝 (μ 1-r.c*μ 0)) := by
  obtain ⟨a,hp,he⟩ := first_order hw.limit (h.flight μ q)
  have hi := he.div_const (exp r.κ)
  rw [offset,Reference.offset,add_sub_cancel_right,mul_assoc (exp r.κ) r.c,← mul_sub,
    mul_div_cancel_left₀ _ (exp_pos _).ne'] at hi
  apply h.tend
  apply hi.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [(h.normalized ht _ _).2,(h.transfer hp).2,Reference.left (h.zero.le.trans ht),scale]
  unfold kinetic
  have := r.o.npos (h.zero.le.trans ht)
  field_simp

end Radial

end
end Tidal.Transport
