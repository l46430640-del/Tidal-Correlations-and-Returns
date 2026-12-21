import Tidal.Projection.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

theorem adjoint_read {A : Three (Z s.K)} (h : MRead s m A) :
    MRead s (fun i => (m i)ᴴ) Aᴴ := fun i j => (h j i).star

theorem sum_read (h : MRead s m (diag X Y Z')) :
    CRead s (fun i => Matrix.trace (m i)) (X+Y+Z') := by
  simpa only [diag,Matrix.trace_diagonal,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,← add_assoc] using
    (trace_read h)

theorem quadratic_read (h : MRead s m (diag X Y Z')) :
    CRead s (fun i => invariant (m i)) (X^2+Y^2+Z'^2) := by
  have hu := h.mul h
  rw [Guard.mul_diag] at hu
  simpa only [Precision.invariant,sq] using (sum_read hu)

theorem cubic_read (h : MRead s m (diag X Y Z')) :
    CRead s (fun i => third (m i)) (X^3+Y^3+Z'^3) := by
  have hu := h.mul h
  rw [Guard.mul_diag] at hu
  have hv := hu.mul h
  rw [Guard.mul_diag] at hv
  simpa only [Critical.third,pow_succ,pow_zero,one_mul] using (sum_read hv)

theorem power_read (h : MRead s m (diag X Y Z')) :
    Read s (fun i => power (m i)) (ns X+ns Y+ns Z') := by
  simpa [total,diag,Fin.sum_univ_succ,add_assoc] using h.power

theorem matched {fast : Prop} {z : s.K} (hz : z ≠ 0)
    (h : Read s (fun i => ‖third (foot (m i))‖^2) z)
    (h' : Read s (fun i => model (m i) fast) z) :
    Read s (fun i => defect (m i) fast) 0 := by
  simpa only [defect,div_self hz,sub_self] using (h.div h' hz).sub (Read.one s)

end
end Tidal.Projection
