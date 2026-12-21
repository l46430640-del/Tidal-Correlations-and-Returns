import Tidal.Transport.Aperture
import Tidal.Transport.Variation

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

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

/-- If the second initial connection varies spatially, the canonical
momentum error has no finite uniform bound, even at zero first charge. -/
theorem unbounded (hn : ¬∀ x y, s.b 1 x = s.b 1 y) :
    ∀ᶠ T in atTop, ∀ B : ℝ, ∃ z : Space, z.1.1 0 = 0 ∧
      B < |(flow s T z).1.2 1-(finish s z).1.2 1| := by
  obtain ⟨x,d,ε,hd,hε,hx⟩ := nonconstant (s.initial.smooth 1) hn
  have he : Tendsto (remaining r l) atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using! (hw.limit.const_sub l).div_const (exp r.κ)
  filter_upwards [eventually_ge_atTop s.A,r.time_late.eventually (he.eventually_lt_const hε),
    r.time_late.eventually (late r.o)] with T hT ht hu B
  let t := r.time T
  have ht0 := h.nonneg T
  have hp : 0 < remaining r l t := div_pos (hw.left ht0) (exp_pos _)
  let e := exp (-r.clock t)*r.o.h t/s.K
  let b := d*(remaining r l t/2)
  have hb : 0 < b := by unfold b; positivity
  let m := (|B+e|+1)/b
  have hm : 0 < m := by unfold m; positivity
  have hs : B+e < m*b := by
    rw [show m*b = |B+e|+1 from div_mul_cancel₀ _ hb.ne']
    exact (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨z,hμ,hz,hl,hr⟩ := h.aperture hw hu x hm.le
  have ha := h.difference hw ht0 hμ
  have hi : 0 ≤ x-(flow s (r.clock t) z).1.2 0 := (half_pos hp).le.trans hl
  dsimp only at ha
  rw [hz,abs_of_pos hm] at ha
  have hv := hx _ (show |x-(flow s (r.clock t) z).1.2 0| < ε by
    rw [abs_of_nonneg hi]; exact hr.trans_lt ht)
  rw [abs_of_nonneg hi] at hv
  have hj := hs.trans_le ((mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hl hd.le).trans hv) hm.le).trans ha)
  refine ⟨z,by rw [hμ]; rfl,?_⟩
  have hh := lt_of_add_lt_add_right hj
  rwa [show r.clock t = T from h.earlier hT] at hh

theorem sharp_strip {B : ℝ} (hB : 0 ≤ B) :
    TendstoUniformlyOn (flow s) (finish s) atTop (Optical.strip B) ↔
    ∀ x y, s.b 1 x = s.b 1 y := by
  refine ⟨fun hh => ?_,fun hc => h.uniform_strip hw hc B⟩
  by_contra hn
  obtain ⟨T,ht,hv⟩ := ((h.unbounded hw hn).and
    (Metric.tendstoUniformlyOn_iff.mp hh 1 one_pos)).exists
  obtain ⟨z,hz,hp⟩ := ht 1
  have hs : z ∈ Optical.strip B := by change |z.1.1 0| ≤ B; rwa [hz,abs_zero]
  have he := hv z hs
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff] at he
  have hi := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)).mp he.1.2 1
  rw [Real.dist_eq] at hi
  exact hi.not_ge hp.le

end Radial

end
end Tidal.Transport
