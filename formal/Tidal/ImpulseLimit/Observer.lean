import Tidal.ImpulseLimit.Joint
import Tidal.Transport.Momentum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ImpulseLimit
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Scattering
open scoped Classical
variable {o : Orbit} {t u c m k : ℝ} {q : Plane} {z : Joint.Space}

open Geometry Replica
variable {s : Model} {r : Reference} {μ : Plane} {T : ℝ}
theorem drive_normal (b : Sky) (a : Mark) (p : Plane) :
    b.drive a p = b.drive (label 0 ![a.m,a.k-a.c*a.m]) p := by
  have he (x : ℝ) : b.L a x = b.L (label 0 ![a.m,a.k-a.c*a.m]) x := by
    simp only [L,Q,label,Matrix.cons_val]
    ring
  simp only [drive,force,Sky.slope,W,mass,he]
  rfl

def inputs (s : Model) (r : Reference) (μ q : Plane) : Joint.Space :=
  (![μ 0,exp r.κ*(μ 1-r.c*μ 0)], State.chart r.o 0, Transport.inject s r μ q)

theorem observes (h : Transport.Radial s r) (ht : 0 ≤ t) :
    sample t (inputs s r μ q) = Transport.path s r μ q t 1 := by
  have hf : Flight r.o (label 0 (inputs s r μ q).1) (Transport.path s r μ q) := by
    refine ⟨h.zero,fun u hu => ?_⟩
    rw [show (inputs s r μ q).1 =
      ![(Transport.mark r μ).m,(Transport.mark r μ).k-(Transport.mark r μ).c*(Transport.mark r μ).m]
      by rw [Transport.mismatch]; rfl,← drive_normal]
    exact (h.flight μ q).law _ hu
  have hx : Transport.path s r μ q 0 = (inputs s r μ q).2.2 := Particle.path_zero ..
  rw [sample_eq (o := r.o) rfl,hf.eq ht,hx]

theorem identifies (h : Transport.Radial s r) (μ q : Plane) :
    value (inputs s r μ q) = Transport.scale s r*Transport.residual s μ q :=
  ((h.settles μ q).2.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
    (observes h ht).symm)).limUnder_eq

/-- The estimate uses the present position, mechanical momentum and
radial fields. No terminal connection or horizon length enters it. -/
theorem current (h : Transport.Radial s r) (hT : s.A ≤ T) (μ q : Plane) :
    let v := r.time T
    let θ := r.angle (FreeFall.track s μ q T)
    |s.K*(Transport.kinetic s μ q T-Transport.residual s μ q) -
      2*r.o.n v*(μ 1-r.c*μ 0) + μ 0*impulseMean r.o v/exp r.κ| ≤
      gain (μ 0)*(exp (-T)*r.o.h v) +
      |μ 0| *|cos θ| *r.o.n v*√(4*r.o.n v^2+2*r.o.φ v)/exp r.κ := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨a,ha,he⟩ := g.local_error (h.flight μ q)
  have ht := h.nonneg T
  have hi := he _ ht
  rw [(h.transfer ha).2,(h.normalized ht _ _).1,(h.normalized ht _ _).2,
    ← (h.copy ht 0).area,Model.R,Reference.site,h.earlier hT,
    Scattering.offset,Reference.offset,add_sub_cancel_right,Transport.scale] at hi
  dsimp only [Transport.kinetic]
  apply le_of_mul_le_mul_left _ (exp_pos r.κ)
  have hh (x : ℝ) : exp r.κ * |x| = |exp r.κ*x| := by rw [abs_mul,abs_of_pos (exp_pos r.κ)]
  rw [hh]
  convert! hi using 1
  · congr 1
    field_simp
  field_simp

theorem uniform (h : Transport.Radial s r) (hT : s.A ≤ T) (μ q : Plane) :
    let H := r.o.h (r.time T)
    s.K * |Transport.kinetic s μ q T-Transport.residual s μ q| ≤
      (gain (μ 0)*exp (-T)+2*|μ 1-r.c*μ 0|+6*|μ 0| *H/exp r.κ)*H := by
  have ht := h.nonneg T
  have ha : active (inputs s r μ q) := by
    have hx := r.o.active
    rw [h.zero] at hx
    change 0 < (r.o.p 0)^2 + (State.R (State.chart r.o 0)*sinh (r.o.s 0))^2
    rw [show State.R (State.chart r.o 0) = r.o.R 0 from r.o.area_eq h.zero.le]
    exact hx
  have he := error ha ht
  rw [observes h ht,identifies h,(h.normalized ht _ _).2,amount_eq (o := r.o) h.zero rfl ht,
    ← (h.copy ht 0).area,Model.R,Reference.site,h.earlier hT,← mul_sub,abs_mul,
    abs_of_pos (Transport.scale_pos ..)] at he
  simp only [inputs,amount,Transport.scale,Matrix.cons_val,abs_mul,abs_of_pos (exp_pos r.κ)] at he
  dsimp only [Transport.kinetic]
  apply le_of_mul_le_mul_left _ (exp_pos r.κ)
  convert! he using 1
  · ring
  field_simp

end
end Tidal.ImpulseLimit
