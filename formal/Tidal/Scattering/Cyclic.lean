import Tidal.Uniqueness.Torus
import Tidal.Liouville.Launch

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! The cyclic coordinates are translations by functions of the
four noncyclic variables. Their limits depend continuously on all
four, including at the exceptional terminal momenta. -/

variable {o : Orbit} {t : ℝ} {c : ℝ}

def polar (o : Orbit) (c : ℝ) := c-2*o.h o.a
def marks (o : Orbit) (c : ℝ) (z : Launch) := label (polar o c) z.1
def ray (o : Orbit) (c : ℝ) (z : Launch) := path o (marks o c z) z.2
def u (o : Orbit) (c : ℝ) (z : Launch) := velocity o (marks o c z) (ray o c z)
def angle (o : Orbit) (c : ℝ) (z : Launch) (t : ℝ) := ray o c z t 0

theorem speeds (h0 : o.a = 0) (ht : 0 ≤ t) (c : ℝ) :
    Continuous (fun z => firstRate o c (angle o c z) (u o c z) t) ∧
    Continuous (fun z => secondRate o (angle o c z) (u o c z) t) := by
  have hs := h0.le.trans ht
  have hx : Continuous (fun z => angle o c z t) :=
    (continuous_apply 0).comp (continuous_path o (polar o c) ht)
  have hp : Continuous (fun z => ray o c z t 1) :=
    (continuous_apply 1).comp (continuous_path o (polar o c) ht)
  have hu : Continuous (fun z => U o t (angle o c z t)) := by
    unfold U
    apply Continuous.div continuous_const _ (fun _ => (root_pos ..).ne')
    unfold root cone
    fun_prop
  have hb : Continuous (fun z => base o t (angle o c z t)) := by
    unfold base root cone
    fun_prop
  have hv : Continuous (fun z => V o t (angle o c z t)) := by
    unfold V root cone
    fun_prop
  have hw : Continuous (fun z => (back o t).W (marks o c z) (angle o c z t) (ray o c z t 1)) := by
    unfold Sky.W mass Sky.L Sky.Q Sky.F cone marks label
    fun_prop
  have hg : Continuous (fun z => (u o c z t).G) :=
    hw.div hb (fun _ => (base_pos hs _).ne')
  have hr : Continuous (fun z => rate o (angle o c z) (u o c z) t) := by
    refine Continuous.div ?_ hg (fun z => ((flies h0 (marks o c z) z.2).projects.unit _ ht).1.ne')
    unfold lapse root cone
    fun_prop
  have hz : Continuous (fun z => (u o c z t).b) := hp.div hb (fun _ => (base_pos hs _).ne')
  have ha : Continuous (fun z => angleRate o (angle o c z) (u o c z) t) :=
    (hr.mul hz).div hb (fun _ => (base_pos hs _).ne')
  have hy : Continuous (fun z => (u o c z t).y) := by
    refine Continuous.div (f := fun z => (back o t).L (marks o c z) (angle o c z t)) ?_ hv
      (fun _ => (V_pos hs _).ne')
    unfold Sky.L Sky.Q marks label
    fun_prop
  have hi : Continuous (fun z => (u o c z t).x) :=
    ((continuous_apply 0).comp continuous_fst).div hu (fun _ => (U_pos ..).ne')
  have h₁ := hi.div hu (fun _ => (U_pos ..).ne')
  constructor
  · have hq : Continuous (fun z => shear o c t (angle o c z t)) := by
      unfold shear
      fun_prop
    have hA : Continuous (fun z => A₁ o c t (angle o c z t)) := by
      unfold A₁
      fun_prop
    exact (hr.mul (h₁.sub ((hq.mul hy).div hv (fun _ => (V_pos hs _).ne')))).sub (hA.mul ha)
  exact ((hr.mul hy).div hv (fun _ => (V_pos hs _).ne')).sub (continuous_const.mul ha)

end
end Tidal.Scattering
