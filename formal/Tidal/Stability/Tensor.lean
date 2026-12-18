import Tidal.Stability.Polarizations

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain Tidal.Frame
open scoped Classical ContDiff

/-! Smoothness of the frame curvature as a polynomial in the
wave variables and their first spatial derivatives. -/

abbrev At (p : Test) (a : Test → ℝ) := ContDiffAt ℝ ∞ a p

structure Rows (p : Test) (a : Test → Rates) : Prop where
  n : At p (fun x => (a x).n)
  w : At p (fun x => (a x).w)
  v : At p (fun x => (a x).v)
  g : At p (fun x => (a x).g)
  z : At p (fun x => (a x).z)
  q : At p (fun x => (a x).p)
  H : At p (fun x => (a x).H)
  t : At p (fun x => (a x).a)

variable {p : Test}

theorem Rows.connection {a : Test → Rates} (h : Rows p a) (i j k : Axis) :
    ContDiffAt ℝ ∞ (fun x => gamma (a x) i j k) p := by
  obtain ⟨hn,hw,hv,hg,hz,hq,hH,ht⟩ := h
  unfold At at *
  cases i <;> cases j <;> cases k <;> simp only [gamma,tr] <;> fun_prop

theorem smooth_jet {j : Test → Jet} (a : Rows p (fun v => (j v).u))
    (b : Rows p (fun v => (j v).b)) (c : Rows p (fun v => (j v).t)) (i k l m : Axis) :
    At p (fun v => Frame.curvature (j v) i k l m) := by
  have hd (s t x y : Axis) : ContDiffAt ℝ ∞ (fun v => Frame.derivative (j v) s t x y) p := by
    cases s
    · exact c.connection t x y
    · exact contDiffAt_const
    · exact contDiffAt_const
    exact b.connection t x y
  have hh := a.connection
  unfold At
  simp only [Frame.curvature,contract,← torsion]
  fun_prop

theorem smooth_tensor {w u y z D a b c d : Test → ℝ}
    (hw : At p w) (hu : At p u) (hy : At p y) (hz : At p z) (hd : At p D)
    (ha : At p a) (hb : At p b) (hc : At p c) (he : At p d)
    (i k l m : Axis) :
    At p (fun v => Frame.curvature
      (Vacuum.full (w v) (u v) (y v) (z v) (D v) (a v) (b v) (c v) (d v)) i k l m) := by
  unfold At at *
  apply smooth_jet (j := fun v => Vacuum.full
    (w v) (u v) (y v) (z v) (D v) (a v) (b v) (c v) (d v)) <;>
    constructor <;> simp only [At,Vacuum.full,Vacuum.form,Vacuum.variation,tr] <;> fun_prop

end
end Tidal.Stability
