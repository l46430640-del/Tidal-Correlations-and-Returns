import Tidal.Transport.Inverse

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


theorem continuous_rest (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) :
    Continuous (rest s r g) := by
  have hm : Continuous (Optical.mechanical g) := by
    unfold Optical.mechanical FinalGauge.first
    fun_prop
  apply ((hm.comp (smooth_encode s r).continuous).div_const (scale s r)).congr
  intro z
  rw [Function.comp_apply,mechanical,mul_div_cancel_left₀ _ (scale_pos s r).ne']

theorem gain_pos (m : ℝ) : 0 < gain m := by unfold gain; positivity

namespace Radial
variable (h : Radial s r)
include h

/-- The normalized transverse momentum converges uniformly over
the entire phase space. No optical horizon is needed. -/
theorem adjusted (g : FinalGauge r.o r.offset) :
    TendstoUniformly (fun T z => rest s r g (flow s T z)/gain (z.1.1 0))
      (fun z => residual s z.1.1 z.1.2/gain (z.1.1 0)) atTop := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.mul (r.o.h_zero.comp r.time_late)).div_const s.K
  rw [zero_mul,zero_div] at ht
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop s.A,ht.eventually_lt_const he] with T hT hv z
  rw [dist_comm,Real.dist_eq,← sub_div,abs_div,abs_of_pos (gain_pos _)]
  apply lt_of_le_of_lt _ hv
  rw [div_le_div_iff₀ (gain_pos _) s.positive,mul_comm _ s.K,mul_comm _ (gain _)]
  exact h.estimate g hT z.1.1 z.1.2

theorem continuous_residual : Continuous (fun p : Launch => residual s p.1 p.2) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have hc : Continuous (fun z : Space => gain (z.1.1 0)) := by unfold gain; fun_prop
  have he := (h.adjusted g).continuous ((eventually_ge_atTop s.A).mono fun T hT => by
    obtain ⟨e,he,_,_⟩ := h.finite_homeo hT
    rw [← he]
    exact ((continuous_rest s r g).comp e.continuous).div hc (fun _ => (gain_pos _).ne')).frequently
  apply ((he.mul hc).comp (continuous_id.prodMk (continuous_const (y := (0:Plane))))).congr
  intro p
  exact div_mul_cancel₀ _ (gain_pos _).ne'

end Radial

end
end Tidal.Transport
