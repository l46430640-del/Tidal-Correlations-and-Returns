import Tidal.Dial.Quiet
import Tidal.Plateau.Scalar
import Tidal.Principal.Polar

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open Tidal.Frame Optics
open scoped Matrix.Norms.Frobenius

variable {v : Velocity} {c : ℂ}

theorem energy (hv : v.unit) : ‖Boost.matrix v‖ ^ 2 + 1 = 4 * v.G^2 := by
  have h := (Principal.square (Boost.matrix v)).2
  rw [Principal.recover hv] at h
  have hp : 0 ≤ power (Boost.matrix v) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [← Precision.frobenius,Optics.weight,sq_sqrt hp]
  linarith

theorem inverse (hv : v.unit) (hc : c ≠ 0) (M N : Mat) :
    Optics.weight (M - Precision.pull v c N) ≤
      4 * v.G^2 / ‖c‖ * Optics.weight (c • turn v M - N) := by
  have he := Precision.error_identity hv hc M N
  dsimp only at he
  rw [Precision.frobenius,Precision.frobenius,he]
  apply (norm_mul_le ..).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)).trans
  rw [Matrix.frobenius_norm_transpose,norm_smul,norm_smul,norm_inv,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,Optics.amp,abs_of_pos (div_pos one_pos hv.1)]
  have hg := hv.1
  have hp := norm_pos_iff.mpr hc
  field_simp
  nlinarith only [energy hv, norm_nonneg (c • turn v M - N)]

variable {A₀ C x : ℝ} {b : Logbook A₀ C x} {t : ℝ}

def normalized (b : Logbook A₀ C x) (t : ℝ) (N : Mat) :=
  Precision.pull (b.v t) (Dial.unit b.a.o b.θ t) N

/-- A bound uniform in the orbit and launch. No lower bound on the
limiting momentum, or even a choice of limiting velocity, is needed. -/
theorem reduce (ht : 0 ≤ t) (N : Mat) :
    Dial.q (normalized b t N) = Dial.q N ∧
    Optics.weight (A (body b.a b.θ t) - normalized b t N) ≤
      (320*b.start.G*b.a.o.R t)^2 * Optics.weight (b.tide t-N) := by
  have ht' := b.geodesic.zero.le.trans ht
  have hr := pose_valid ht' (b.θ t)
  have hp := base_pos ht' (b.θ t)
  have hv := b.geodesic.unit _ ht
  have hc := Spectral.factor_ne hr (lapse_pos ht' (b.θ t))
  have he := Dial.unboost hv hc N
  refine ⟨(Dial.ratios hv hc (normalized b t N)).1.symm.trans (congrArg Dial.q he),?_⟩
  apply (inverse hv hc (A (body b.a b.θ t)) N).trans
  have hs : b.tide t = Dial.unit b.a.o b.θ t • turn (b.v t) (A (body b.a b.θ t)) := by
    rw [Logbook.tide,Instant.matrix,Boost.rest,physical_eq hr,Matrix.mul_smul,
      Matrix.smul_mul]
    rfl
  rw [hs]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ Optics.weight _ from sqrt_nonneg _)
  have hl : lapse b.a.o t (b.θ t) = b.a.o.R t * base b.a.o t (b.θ t) := by
    rw [lapse,Frame.base]; ring
  have hh := (Duration.bound b.track.tail b.geodesic ht).trans
    (Duration.at_zero b.track.tail b.geodesic.zero b.zero _ _ (b.geodesic.unit _ le_rfl))
  rw [Spectral.factor_norm hr,hl,one_div,div_inv_eq_mul]
  have hR := b.a.o.rpos ht'
  calc
    _ = (4*(base b.a.o t (b.θ t)*(b.v t).G)*b.a.o.R t)^2 := by ring
    _ ≤ (4*(80*(b.v 0).G)*b.a.o.R t)^2 := by
      have hg := hv.1
      gcongr
    _ = _ := by rw [Logbook.start]; ring

end Sensor

end
end Tidal.Letter
