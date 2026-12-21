import Tidal.Transport.Volume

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

theorem bounded (hc : Continuous f) (hp : Function.Periodic f s.P) :
    ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := 0+s.P)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C,le_max_left ..,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico s.period x 0
  rw [he,← Real.norm_eq_abs]
  exact (hC y (Ico_subset_Icc_self hy)).trans (le_max_right _ _)

def Slope (f : ℝ → ℝ) (L : ℝ) := ∀ x y, |f x-f y| ≤ L*|x-y|

theorem slope_of_deriv {v : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (v x) x)
    (hv : ∀ x, |v x| ≤ L) : Slope f L := by
  intro x y
  obtain ⟨z,_,hz⟩ := Pulse.mean (t := y) (u := x) fun t _ => hd t
  rw [hz,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hv z) (abs_nonneg _)

theorem primitive_bound (s : Model) (i : Fin 2) :
    ∃ M, 0 ≤ M ∧ Slope (antiderivative (s.b i)) M := by
  obtain ⟨M,hM,hh⟩ := bounded (s.initial.smooth i).continuous (s.initial.loop i)
  exact ⟨M,hM,slope_of_deriv (antiderivative_diff (s.initial.smooth _)) hh⟩

theorem variation (s : Model) (i : Fin 2) : ∃ L, 0 ≤ L ∧ Slope (s.b i) L := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp (s.initial.smooth i)
  have hp : Function.Periodic (deriv (s.b i)) s.P := by
    intro x
    have he : (fun y => s.b i (y+s.P)) = s.b i := funext (s.initial.loop i)
    have hx := (hd (x+s.P)).hasDerivAt.comp_add_const x s.P
    rw [he] at hx
    exact hx.deriv.symm
  obtain ⟨L,hL,hh⟩ := bounded hc.continuous hp
  exact ⟨L,hL,slope_of_deriv (fun x => (hd x).hasDerivAt) hh⟩

theorem final_variation (s : Model) (r : Reference) (g : FinalGauge r.o r.offset) :
    ∃ L, 0 ≤ L ∧ Slope (fun x => final s r g x 0) L := by
  obtain ⟨B,hB,hb⟩ := variation s 0
  refine ⟨B+|g.wave|/s.K,add_nonneg hB (div_nonneg (abs_nonneg _) s.positive.le),fun x y => ?_⟩
  simp only [final,FinalGauge.first,Matrix.cons_val,add_sub_add_comm,← sub_div,
    sub_self,zero_add,← mul_sub]
  rw [add_mul]
  apply (abs_add_le ..).trans
  refine add_le_add (hb x y) ?_
  have hk := s.positive
  rw [abs_div,abs_mul,abs_of_pos (scale_pos s r)]
  have he := abs_cos_sub_cos_le (r.angle x) (r.angle y)
  rw [Reference.angle,Reference.angle,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (exp_pos _)] at he
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (scale_pos ..).le).trans_eq ?_
  unfold scale
  field_simp

def remaining (r : Reference) (l t : ℝ) := (l-horizon r.o t)/exp r.κ

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem displacement (ht : 0 ≤ t) (z : Space) :
    |(flow s (r.clock t) z).1.2 0 - (finish s z).1.2 0| ≤ remaining r l t := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  have he : |(Optical.phase r.o r.offset (encode s r z) t).1.2 0 -
      (Optical.land g (encode s r z)).1.2 0| ≤ l-horizon r.o t :=
    hw.bearing r.offset _ ht
  rw [← h.conjugate ht,← (h.ends hw g _).2] at he
  change |r.angle _-r.angle _| ≤ _ at he
  rw [Reference.angle,Reference.angle,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (exp_pos _),mul_comm] at he
  exact (le_div_iff₀ (exp_pos _)).mpr he

end Radial

end
end Tidal.Transport
