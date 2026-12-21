import Tidal.Transport.Launch
import Tidal.Scattering.Estimate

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

def current (s : Model) (T x : ℝ) : Plane := ![s.G (T,x),s.H (T,x)]

def final (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) (x : ℝ) : Plane :=
  ![s.b 0 x + g.first (r.angle x)/scale s r,s.b 1 x + 2*r.o.n r.o.a/s.K]

def kinetic (s : Model) (μ q : Plane) (T : ℝ) := FreeFall.phase s μ q T 1

def momentum (s : Model) (μ q : Plane) (T : ℝ) :=
  kinetic s μ q T + Marked.pairing μ (current s T (track s μ q T))

def evolve (s : Model) (μ : Plane) (T : ℝ) (q : Plane) : Plane :=
  ![track s μ q T,momentum s μ q T]

theorem initial (s : Model) (μ q : Plane) : evolve s μ s.A q = q := by
  apply funext
  intro i
  fin_cases i
  · exact (FreeFall.launch ..).1
  change momentum s μ q s.A = q 1
  rw [momentum,kinetic,(FreeFall.launch ..).1,FreeFall.data,current,Model.G,Model.H,Marked.data,
    Marked.data]
  exact sub_add_cancel _ _

namespace Radial
variable (h : Radial s r)
include h

theorem connection (ht : 0 ≤ t) (x : ℝ) :
    s.G (r.site t x) = s.b 0 x+A₁ r.o r.offset t (r.angle x)/scale s r ∧
    s.H (r.site t x) = s.b 1 x+A₂ r.o t/s.K := by
  have hv : Vertical s r 0 t x := fun u hu => h.copy ((uIcc_of_le ht ▸ hu : u ∈ Icc 0 t).1) _
  obtain ⟨ha,hb⟩ := hv.fixed
  obtain ⟨he,hf⟩ := connection_zero r.o r.offset (r.angle x)
  rw [h.zero] at he hf
  have hg : s.G (r.site 0 x) = s.b 0 x := by rw [Reference.site,h.start,Model.G,Marked.data]
  have hh : s.H (r.site 0 x) = s.b 1 x := by rw [Reference.site,h.start,Model.H,Marked.data]
  rw [horizontal,horizontal,h.first,he,hg,mul_zero,one_div,mul_comm (scale s r)⁻¹,← div_eq_mul_inv] at ha
  rw [lateral,lateral,r.factor,hf,hh,mul_zero,one_div,mul_comm s.K⁻¹,← div_eq_mul_inv] at hb
  exact ⟨by linarith only [ha],by linarith only [hb]⟩

theorem limit (g : FinalGauge r.o r.offset) (α : ℝ → ℝ) :
    Tendsto (fun T => current s T (α T)-final s r g (α T)) atTop (𝓝 0) := by
  apply h.tend
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have he := (g.tends (r.angle ∘ α ∘ r.clock)).div_const (scale s r)
    rw [zero_div] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    change _ = s.G (r.site t (α (r.clock t)))-(s.b 0 _+g.first _/scale s r)
    rw [(h.connection ht _).1]
    simp only [Function.comp_apply]
    ring
  have he := ((lapse_limit r.o).const_mul (-2)).div_const s.K
  rw [mul_zero,zero_div] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change _ = s.H (r.site t (α (r.clock t)))-(s.b 1 _+2*r.o.n r.o.a/s.K)
  rw [(h.connection ht _).2,A₂]
  ring

theorem canonical (ht : 0 ≤ t) (μ q : Plane) :
    piAt r.o r.offset (μ 0) (exp r.κ*μ 1) (path s r μ q) t =
      scale s r*(momentum s μ q (r.clock t)-shift s μ (track s μ q (r.clock t))) := by
  obtain ⟨he,hf⟩ := h.normalized ht μ q
  obtain ⟨hg,hh⟩ := h.connection ht (track s μ q (r.clock t))
  rw [Reference.site] at hg hh
  simp only [piAt,he,hf,momentum,kinetic,shift,Marked.pairing,current,Matrix.cons_val,hg,hh]
  have := s.positive
  unfold scale
  field_simp
  ring

end Radial

end
end Tidal.Transport
