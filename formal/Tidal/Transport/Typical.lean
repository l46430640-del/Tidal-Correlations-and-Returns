import Tidal.Transport.Deck
import Tidal.Transport.Residual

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

def Clear (s : Model) (r : Reference) (μ q : Plane) :=
  residual s μ q ≠ 0 ∧ sin (r.angle (endPlane s μ q 0)) ≠ 0

theorem inject_ae (s : Model) (r : Reference) (μ : Plane) :
    Measure.QuasiMeasurePreserving (inject s r μ) volume volume := by
  refine ⟨(continuous_inject ..).measurable,?_⟩
  rw [area_scale]
  exact fun V hv => by rw [Measure.smul_apply,hv,smul_zero]

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem terminal_pair (μ q : Plane) :
    endpoint r.o (mark r μ) (inject s r μ q) =
      ![r.angle (endPlane s μ q 0),scale s r*residual s μ q] := by
  have he := hw.arrives (mark r μ) (inject s r μ q)
  apply tendsto_nhds_unique he
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · apply ((r.continuous.tendsto _).comp
      ((tendsto_pi_nhds.mp (h.plane hw μ q) 0).comp r.late)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (h.normalized ht μ q).1.symm
  exact (h.settles μ q).2

theorem clear_plane (μ : Plane) : ∀ᵐ q ∂MeasureTheory.volume, Clear s r μ q := by
  apply ((inject_ae s r μ).ae (hw.generic (mark r μ))).mono
  intro q hq
  rw [h.terminal_pair hw] at hq
  exact ⟨right_ne_zero_of_mul hq.1,hq.2⟩

theorem clear : ∀ᵐ z : Space ∂MeasureTheory.volume, Clear s r z.1.1 z.1.2 := by
  have hc : Continuous (fun p : Launch => endPlane s p.1 p.2) := (h.shape hw).joint.snd
  have he := h.continuous_residual
  have hm : MeasurableSet {z : Launch | Clear s r z.1 z.2} :=
    ((isOpen_ne_fun he continuous_const).inter (isOpen_ne_fun
      (continuous_sin.comp (r.continuous.comp ((continuous_apply 0).comp hc))) continuous_const)).measurableSet
  have hh : ∀ᵐ z : Launch ∂MeasureTheory.volume, Clear s r z.1 z.2 := (Measure.ae_prod_iff_ae_ae hm).mpr (.of_forall fun μ => h.clear_plane hw μ)
  exact Measure.quasiMeasurePreserving_fst.ae hh

theorem regular_launch (z : Space) (hz : Clear s r z.1.1 z.1.2) :
    Axial s r z.1.1 z.1.2 ∧ Exact Optical.form (finish s) (duration s) z ∧
      ∃ J : Set ℝ, IsCompact J ∧ Returns.Clear r J ∧ ∀ᶠ T in atTop, track s z.1.1 z.1.2 T ∈ J := by
  obtain ⟨_,hk,ha,δ,hδ,hd⟩ := Returns.extend (J := {endPlane s z.1.1 z.1.2 0})
    isCompact_singleton (show Returns.Clear r _ from by rintro x (rfl : _ = _); exact hz.2)
  refine ⟨h.axial hz.1,h.action hw hz.1,_,hk,ha,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (h.plane hw z.1.1 z.1.2) 0) δ hδ]
    with T ht
  exact hd _ rfl _ (le_of_lt ht)

end Radial

end
end Tidal.Transport
