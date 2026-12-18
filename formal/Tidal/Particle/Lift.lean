import Tidal.Particle.Integrals

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Integrating the cyclic coordinates and proper time completes a
geodesic with arbitrary starting point in the two Killing directions. -/

open Axis Sky

def rate (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  lapse o t (θ t)/(u t).G

def angleRate (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  rate o θ u t*(u t).b/base o t (θ t)

def firstRate (o : Orbit) (c : ℝ) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  rate o θ u t*((u t).x/U o t (θ t)-shear o c t (θ t)*(u t).y/V o t (θ t))-
    A₁ o c t (θ t)*angleRate o θ u t

def secondRate (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  rate o θ u t*(u t).y/V o t (θ t)-A₂ o t*angleRate o θ u t

def direction (o : Orbit) (c : ℝ) (θ : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) : Frame.Vector :=
  ⟨1,firstRate o c θ u t,secondRate o θ u t,angleRate o θ u t⟩

def proper (o : Orbit) (θ : ℝ → ℝ) (u : ℝ → Velocity) := primitive 0 (rate o θ u)

namespace Geodesic
variable {o : Orbit} {θ : ℝ → ℝ} {u : ℝ → Velocity} {t : ℝ} (h : Geodesic o θ u)
include h

theorem rate_pos (ht : 0 ≤ t) : 0 < rate o θ u t :=
  div_pos (lapse_pos (h.zero.le.trans ht) _) (h.unit _ ht).1

theorem rate_cont (ht : 0 ≤ t) : ContinuousAt (rate o θ u) t :=
  (d_lapse (h.zero.le.trans ht) (h.angle t ht)).continuousAt.div
    (h.law t ht O).continuousAt (h.unit _ ht).1.ne'

theorem dproper (ht : 0 ≤ t) :
    HasDerivAt (proper o θ u) (rate o θ u t) t :=
  primitive_deriv (fun _ hs => (h.rate_cont hs).continuousWithinAt) ht

theorem strict : StrictMonoOn (proper o θ u) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (h.dproper ht).continuousAt.continuousWithinAt
  intro t ht
  rw [(h.dproper (interior_subset ht)).deriv]
  exact h.rate_pos (interior_subset ht)

theorem dangle (ht : 0 ≤ t) : HasDerivAt θ (angleRate o θ u t) t := by
  have hb := base_pos (h.zero.le.trans ht) (θ t)
  have hg := (h.unit _ ht).1
  convert! h.angle t ht using 1
  rw [angleRate,rate,← light]
  field_simp

theorem frame (ht : 0 ≤ t) (c : ℝ) (i : Axis) :
    values o c t (θ t) (direction o c θ u t) i = rate o θ u t*(u t).atAxis i := by
  have hs := h.zero.le.trans ht
  have hb := base_pos hs (θ t)
  have hu := U_pos o t (θ t)
  have hv := V_pos hs (θ t)
  have hg := (h.unit _ ht).1
  cases i
  · simp [values,direction,Velocity.atAxis,rate,hg.ne']
  · simp only [values,direction,firstRate,secondRate,Velocity.atAxis]
    field_simp
    ring
  · simp only [values,direction,secondRate,Velocity.atAxis]
    field_simp
    ring
  · simp only [values,direction,angleRate,Velocity.atAxis]
    field_simp

theorem metric (ht : 0 ≤ t) (c : ℝ) :
    let v := direction o c θ u t
    metricAt o c t (θ t) v v = -(rate o θ u t)^2 := by
  simp only [metricAt,Frame.inner,h.frame ht,Velocity.atAxis]
  linear_combination -(rate o θ u t)^2*(h.unit t ht).2

theorem planar (ht : 0 ≤ t) : ContinuousAt (secondRate o θ u) t := by
  have hs := h.zero.le.trans ht
  have hb := (dA₂ hs).continuousAt
  have hy : ContinuousAt (fun s => (u s).y) t := (h.law t ht Y).continuousAt
  have ha : ContinuousAt (angleRate o θ u) t := by
    have hc : ContinuousAt (fun s => (u s).b) t := (h.law t ht B).continuousAt
    exact ((h.rate_cont ht).mul hc).div (d_base hs (h.angle t ht)).continuousAt (base_pos hs _).ne'
  exact (((h.rate_cont ht).mul hy).div (d_V hs (h.angle t ht)).continuousAt
    (V_pos hs _).ne').sub (hb.mul ha)

theorem cyclic (ht : 0 ≤ t) (c : ℝ) : ContinuousAt (firstRate o c θ u) t := by
  have hs := h.zero.le.trans ht
  have hx : ContinuousAt (fun s => (u s).x) t := (h.law t ht X).continuousAt
  have hy : ContinuousAt (fun s => (u s).y) t := (h.law t ht Y).continuousAt
  have ha : ContinuousAt (angleRate o θ u) t := by
    have hc : ContinuousAt (fun s => (u s).b) t := (h.law t ht B).continuousAt
    exact ((h.rate_cont ht).mul hc).div (d_base hs (h.angle t ht)).continuousAt (base_pos hs _).ne'
  have hq := (d_Q hs (h.angle t ht) (mark o c 0 0)).continuousAt
  simp only [shear_eq] at hq
  have hc : ContinuousAt (fun s => A₁ o c s (θ s)) t := by
    have hp : ContinuousOn o.p (Ici o.a) := fun _ hu =>
      (o.flow _ hu).hp.continuousAt.continuousWithinAt
    have hf : ContinuousOn o.φ (Ici o.a) := fun _ hu =>
      (o.flow _ hu).hφ.continuousAt.continuousWithinAt
    have hh : ContinuousOn o.h (Ici o.a) := fun _ hu =>
      (o.dh hu).continuousAt.continuousWithinAt
    have h1 : ContinuousAt (meanA o c) t := by
      unfold meanA
      exact (primitive_deriv (by fun_prop) hs).continuousAt
    have h2 : ContinuousAt (waveA o) t :=
      (primitive_deriv (hp.mul hf) hs).continuousAt
    exact h1.add (h2.mul (h.angle t ht).cos.continuousAt)
  exact ((h.rate_cont ht).mul
    ((hx.div (d_U hs (h.angle t ht)).continuousAt (U_pos ..).ne').sub
      ((hq.mul hy).div (d_V hs (h.angle t ht)).continuousAt (V_pos hs _).ne'))).sub (hc.mul ha)

theorem lift (c x y : ℝ) :
    ∃ X Y : ℝ → ℝ, X 0 = x ∧ Y 0 = y ∧ ∀ t ≥ 0,
      HasDerivAt X (firstRate o c θ u t) t ∧ HasDerivAt Y (secondRate o θ u t) t ∧
      HasDerivAt θ (angleRate o θ u t) t ∧ HasDerivAt (proper o θ u) (rate o θ u t) t := by
  refine ⟨fun s => primitive 0 (firstRate o c θ u) s+x,
    fun s => primitive 0 (secondRate o θ u) s+y,by simp [primitive],by simp [primitive],?_⟩
  intro t ht
  exact ⟨(primitive_deriv (fun _ hs => (h.cyclic hs c).continuousWithinAt) ht).add_const x,
    (primitive_deriv (fun _ hs => (h.planar hs).continuousWithinAt) ht).add_const y,
    h.dangle ht,h.dproper ht⟩

end Geodesic

end
end Tidal.Particle
