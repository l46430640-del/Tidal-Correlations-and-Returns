import Tidal.Snapshot.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

namespace Data
variable (a : Data)

def co (κ x y : ℝ) := a.cosine*cos (exp κ*(y-x))-a.sine*sin (exp κ*(y-x))
def si (κ x y : ℝ) := a.sine*cos (exp κ*(y-x))+a.cosine*sin (exp κ*(y-x))
def hyper := a.C/a.ratio
def slope := a.j/a.ratio
def inverse (κ x y : ℝ) := a.hyper-a.co κ x y*a.slope
def tiltAt (κ x y : ℝ) := (a.slope-a.co κ x y*a.hyper)/a.inverse κ x y

end Data

/-- Carry the phase to any other marked label on this slice. -/
theorem move (ht : o.a ≤ t) (hs : σ^2 = 1) (θ K κ x y : ℝ) :
    let a := readAt o t (θ+exp κ*x) K κ σ
    a.co κ x y = σ*cos (θ+exp κ*y) ∧ a.si κ x y = σ*sin (θ+exp κ*y) := by
  dsimp only [Data.co,Data.si,readAt]
  rw [(angles ht hs ..).1,(angles ht hs ..).2,
    show θ+exp κ*y = (θ+exp κ*x)+exp κ*(y-x) by ring,
    cos_add (θ+exp κ*x),sin_add (θ+exp κ*x)]
  constructor <;> ring

theorem radial (ht : o.a ≤ t) (hs : σ^2 = 1) (θ K κ : ℝ) :
    let a := readAt o t θ K κ σ
    a.hyper = cosh (o.s t) ∧ a.slope = σ*sinh (o.s t) := by
  have hr := o.rpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  dsimp only [Data.hyper,Data.slope,readAt]
  rw [normed ht hs]
  simp only [polar,input,pose,Orbit.j]
  constructor <;> field_simp

theorem circle (ht : o.a ≤ t) (hs : σ^2 = 1) (θ K κ x y : ℝ) :
    let a := readAt o t (θ+exp κ*x) K κ σ
    a.inverse κ x y = cone (o.s t) (θ+exp κ*y) ∧
    a.tiltAt κ x y = σ*tilt (o.s t) (θ+exp κ*y) := by
  intro a
  obtain ⟨hh,hj⟩ := radial ht hs (θ+exp κ*x) K κ
  obtain ⟨hc,_⟩ := move ht hs θ K κ x y
  have hi : a.inverse κ x y = cone (o.s t) (θ+exp κ*y) := by
    rw [Data.inverse,show a.hyper = _ from hh,show a.co κ x y = _ from hc,
      show a.slope = _ from hj,cone,mul_mul_mul_comm,← sq,hs,one_mul]
  refine ⟨hi,?_⟩
  rw [Data.tiltAt,hi,show a.hyper = _ from hh,show a.slope = _ from hj,
    show a.co κ x y = _ from hc,tilt]
  ring

end
end Tidal.Snapshot
