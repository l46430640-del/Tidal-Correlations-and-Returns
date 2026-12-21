import Tidal.Returns.Rebase
import Tidal.Replica.Circuit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

def base (o : Orbit) (κ c θ : ℝ) : Reference := ⟨o,κ,θ,0,c⟩

theorem represents (h : Reduced.Radial o κ c θ P s.g) : Represents (base o κ c θ) s.g :=
  ⟨P,s.g,h,by simp [base,Insertion.act]⟩

/-- Only the Cauchy data on one slice are specified. -/
structure Initial (s : Model) (o : Orbit) (κ c θ : ℝ) : Prop where
  period : exp κ*s.P = 2*π
  time : Landing.clock o κ o.a = s.A
  values : s.g.record s.A = Collar.base o (exp κ) c o.a θ

namespace Initial
variable (h : Initial s o κ c θ)
include h

theorem through : Through s.P (Landing.clock o κ o.a) (Collar.base o (exp κ) c o.a θ) s.g := by
  rw [h.time,← h.values]
  exact s.solution.through _

theorem radial : Reduced.Radial o κ c θ s.P s.g := by
  obtain ⟨g,hg⟩ := Reduced.radial h.period o c θ
  rw [same s.period h.through (hg.through le_rfl)]
  exact hg

theorem entire (B : ℝ) :
    ∃ w : Orbit, w.a = 0 ∧ Landing.clock w κ w.a ≤ B ∧ Reduced.Radial w κ c θ s.P s.g := by
  obtain ⟨w,hw,he,hg⟩ := rebase (B := min B (Landing.clock o κ o.a))
    h.period le_rfl h.through (min_le_right ..)
  exact ⟨w,hw,he.trans_le (min_le_left ..),hg⟩

theorem winds (T : ℝ) : ∃ d, Circuit.Cycle (fun x => s.scalar (T,x)) s.P d := by
  obtain ⟨w,_,ht,hg⟩ := h.entire T
  exact ⟨_,(represents hg).circuit h.period ht⟩

theorem nonzero (p : Point) : s.scalar p ≠ 0 := by
  obtain ⟨_,hd⟩ := h.winds p.1
  exact hd.nonzero p.2

theorem independent : Rigidity.Rank univ
    (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) := by
  let V := {p | LinearIndependent ℝ ![fderiv ℝ (fun q => (s.scalar q).re) p,
    fderiv ℝ (fun q => (s.scalar q).im) p]}
  refine ⟨interior V,subset_univ _,isOpen_interior,?_,fun _ hp => interior_subset hp⟩
  intro p _
  obtain ⟨w,_,ht,hg⟩ := h.entire (p.1-1)
  obtain ⟨U,_,ho,hc,hi⟩ := (represents hg).rank
  apply closure_mono (interior_maximal (show U ⊆ V from fun y hy => hi y hy) ho)
  exact hc ⟨show Landing.clock w κ w.a < p.1 by linarith,mem_univ _⟩

end Initial

end
end Tidal.Returns
