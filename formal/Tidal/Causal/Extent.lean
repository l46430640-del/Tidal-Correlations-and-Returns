import Tidal.Causal.Radius

open Set Filter Topology Real
namespace Tidal.Causal
noncomputable section
open Tidal.Frame Turn Shadow Tidal.Data Tidal.Domain MeasureTheory
open scoped Classical ContDiff

variable {a b β r C c t x A B : ℝ} {T θ : ℝ → ℝ}
  {o : Orbit} {g : Weaver.Metric}

theorem Ray.prefix (h : Ray g T θ a b) (ht : t ∈ Icc a b) : Ray g T θ a t := by
  have hi : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1,uIcc_of_le h.order]
    exact Icc_subset_Icc_right ht.2
  exact ⟨ht.1,h.time.mono hi,h.angle.mono hi,
    h.causal.mono fun _ h' h'' => h' (Icc_subset_Icc_right ht.2 h'')⟩

/-- The open region in which the global metric has a radial representative. -/
structure Window (g : Weaver.Metric) (o : Orbit) (C β r c : ℝ) : Prop where
  regular : Weaver.Cylinder g
  controlled : Tail o C
  sign : |β| = 1
  small : Data.budget o o.a < r
  match_on : Match g o β r c

namespace Window
variable (w : Window g o C β r c)
include w

theorem agrees (ha : o.T o.a ≤ A) (hs : Clear β r (A,x)) :
    (Weaver.radius (A,x)).1 * g.m (Weaver.radius (A,x)) = radialSpeed o A := by
  obtain ⟨u,hu,rfl⟩ := covers o ha
  have hh : strip o β r u x := by
    have hp := reach_pos (o.T u)
    unfold strip
    change 3*r+reach (o.T u) < β*sin x at hs
    rw [show Data.budget o u = reach (o.T u) from rfl]
    linarith only [hs,hp,w.small]
  have he : g.m (Weaver.radius (o.T u,x)) = 1/o.n u :=
    congrFun (w.match_on u hu _ hh) 0
  rw [at_area hu,he,← div_eq_mul_one_div]
  exact congrArg (fun y => y/o.n u) (o.area_eq hu)

theorem extent (h : Ray g T θ a b) (ha : o.T o.a ≤ T a) (hs : Clear β r (T a,θ a)) :
    |θ b-θ a| ≤ radius o (T a) (T b) := by
  have hv (t) (ht : t ∈ Icc a b) :=
    (h.prefix ht).stays w.regular w.controlled w.sign w.small ha hs c w.match_on
  have hd : ∀ᵐ t : ℝ, t ∈ Icc a b → |deriv θ t| ≤ radialSpeed o (T t)*deriv T t := by
    filter_upwards [h.causal] with s hh hu
    obtain ⟨d,hd,hd',he⟩ := hh hu
    have hh := ha.trans (h.mono (left_mem_Icc.mpr h.order) hu hu.1)
    have hp := speed w.regular (Weaver.radius_pos _) he
    rw [hd',hd,w.agrees hh (hv _ hu)] at hp
    exact hp
  have hl := compare (dradius o (T a)) (smooth_radius _ _) h.order h.time h.angle hd
  rwa [show radius o (T a) (T a) = 0 by simp [radius],sub_zero] at hl

end Window

def angle (o : Orbit) (A x v T : ℝ) := x + v * radius o A T
def event (o : Orbit) (A x v T : ℝ) := Weaver.radius (T,angle o A x v T)

def tangent (g : Weaver.Metric) (p : Weaver.Point) (q : ℝ) : Frame.Vector :=
  ⟨1,-g.G p*q,-g.H p*q,q⟩

theorem tangent_norm (s : Weaver.Cylinder g) {p : Weaver.Point} (hp : 0 < p.1) (v : ℝ) :
    let d := tangent g p (v*(p.1*g.m p))
    Frame.inner (Vacuum.eval g p d) (Vacuum.eval g p d) = Vacuum.N g p^2*(v^2-1) := by
  dsimp only [Frame.inner,Vacuum.eval,tangent]
  have h := Vacuum.light s hp
  rw [← h]
  ring

@[simp] theorem zero_angle (o : Orbit) (A x v : ℝ) : angle o A x v A = x := by simp [angle,radius]

theorem dangle (o : Orbit) (A x v T : ℝ) : HasDerivAt (angle o A x v) (v*radialSpeed o T) T :=
  ((dradius o A T).const_mul v).const_add x

theorem smooth_angle (o : Orbit) (A x v : ℝ) : ContDiff ℝ 1 (angle o A x v) :=
  contDiff_const.add (contDiff_const.mul (smooth_radius o A))

end
end Tidal.Causal
