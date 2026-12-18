import Tidal.Rigidity.Center

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
open Turn Tidal.Frame
open Tides

/-! Pointwise rank certificate. At a north polar measurement
with s = 0, p > 0 the two nonzero partials have opposite signs.
No sequence of late epochs is needed. -/

variable {o : Orbit} {t : ℝ}

def growth (H n P R : ℝ) :=
  (4*H+2*P)*(4*H^2+6*H*P+2*P^2)+(16*H+14*P-12*n)*R^2

def turn (H P R : ℝ) := 8*H^2+18*H*P+10*P^2+8*R^2

theorem growth_pos (ht : o.a ≤ t) (hp : 0 < o.p t) :
    0 < growth (o.h t) (o.n t) (o.p t) (o.R t) := by
  have hh := o.hpos ht
  have hr := o.rpos ht
  have h : 0 < 16*o.h t+14*o.p t-12*o.n t := by linarith [o.n_lt ht]
  unfold growth
  positivity

theorem first (ht : o.a < t) (hz : o.s t = 0) :
    dx (even o) (t,0) =
      coeff o (t,0)*o.p t^2*growth (o.h t) (o.n t) (o.p t) (o.R t) := by
  obtain ⟨ha,hb,hc⟩ := values hz
  obtain ⟨da,db,dc⟩ := rates ht.le hz
  apply time (components o).1 ht
  simp only [(surface o _).1]
  convert! (coeff_derivative ht).mul ((da.sub db).add dc) using 1
  simp only [Pi.add_apply,Pi.sub_apply,ha,hb,hc,growth]
  ring

theorem stationary (ht : o.a < t) : dx (odd o) (t,0) = 0 := by
  apply time (components o).2 ht
  simp only [(surface o _).2]
  exact hasDerivAt_const ..

theorem direction (ht : o.a < t) (hz : o.s t = 0) :
    dy (odd o) (t,0) =
      -(coeff o (t,0)*o.p t^2*turn (o.h t) (o.p t) (o.R t)) := by
  let f (u) := slopePart (a₀ o t) (a₁ o t) (a₂ o t) (-cos u) (sin u)
  have hf : DifferentiableAt ℝ f 0 := by unfold f slopePart; fun_prop
  have he : (fun u => odd o (t,u)) = fun u => coeff o (t,0)*(sin u*f u) := by
    funext u
    simp [odd,f,h,z,coeff,hz,tilt,spin,cone]
  apply angle (components o).2 ht
  rw [he]
  convert! ((Real.hasDerivAt_sin 0).mul hf.hasDerivAt).const_mul (coeff o (t,0)) using 1
  obtain ⟨ha,hb,hc⟩ := values hz
  simp only [sin_zero,cos_zero,f,ha,hb,hc,slopePart,turn]
  ring

theorem at_zero (ht : o.a < t) (hz : o.s t = 0) (hp : 0 < o.p t) :
    wedge (even o) (odd o) (t,0) < 0 := by
  have hh := o.hpos ht.le
  have hr := o.rpos ht.le
  have hc := coeff_pos (x := (t,0)) ht.le
  have hg := growth_pos ht.le hp
  rw [wedge,stationary ht,mul_zero,sub_zero,first ht hz,direction ht hz]
  unfold turn
  exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))

theorem increasing_zero (o : Orbit) : ∃ t, o.a < t ∧ o.s t = 0 ∧ 0 < o.p t := by
  obtain ⟨u,hu,hs⟩ := o.zero_later le_rfl
  rcases lt_or_gt_of_ne (o.simple hu.le hs) with hp|hp
  · obtain ⟨v,hv⟩ := o.next_exists hu.le hs
    exact ⟨v,hu.trans hv.ordered,hv.right,pos_of_mul_neg_right hv.reversal hp.le⟩
  exact ⟨u,hu,hs,hp⟩

theorem inhomogeneous (o : Orbit) :
    Rank (active o) (fun x => (scalar o x).re) (fun x => (scalar o x).im) := by
  obtain ⟨u,hu,hz,hp⟩ := increasing_zero o
  have he := nonzero (stable o) (fg o) (opened o) (convex o)
    (components o).1 (components o).2 (y := (u,0)) hu (at_zero hu hz hp).ne
  apply he.congr (opened o)
  · intro x hx
    simp only [scalar_eq (x := x) (o := o) (le_of_lt hx)]
  intro x hx
  simp only [scalar_eq (x := x) (o := o) (le_of_lt hx)]

end
end Tidal.Rigidity
