import Tidal.Symmetry.Killing
import Tidal.Data.Arcs
import Mathlib.Topology.Instances.AddCircle.Real

open Set Filter Topology Real
namespace Tidal.Torus
noncomputable section
open Tidal.Frame Tidal.Weaver Tidal.Vacuum
open scoped Classical ContDiff

/-! The three angular coordinates and their periods. The frame
components always use tangent vectors lifted in these coordinates. -/

abbrev Angle := AddCircle L
abbrev Unit := AddCircle (1:ℝ)
abbrev Group2 := Unit × Unit
abbrev Space := Angle × Group2
abbrev Lift := ℝ × ℝ × ℝ

def base (x : ℝ) : Angle := x
def fiber (x y : ℝ) : Group2 := (x,y)
def point (a : Lift) : Space := (base a.1,fiber a.2.1 a.2.2)
def translate (g : Group2) (p : Space) : Space := (p.1,p.2+g)

local instance : Fact (0 < L) := ⟨Weaver.pos⟩

theorem circles :
    IsCoveringMap base ∧ IsCoveringMap (fun x : ℝ => (x : Unit)) ∧
      IsCompact (univ : Set Space) :=
  ⟨AddCircle.isCoveringMap_coe L,AddCircle.isCoveringMap_coe 1,isCompact_univ⟩

theorem projection : IsQuotientMap (Prod.fst : Space → Angle) :=
  isOpenMap_fst.isQuotientMap continuous_fst (fun x => ⟨(x,0),rfl⟩)

theorem act :
    Continuous (fun x : Group2 × Space => translate x.1 x.2) ∧
    (∀ p, translate 0 p = p) ∧ (∀ g h p, translate (g+h) p = translate g (translate h p)) := by
  refine ⟨continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst),?_,?_⟩
  · intro p; simp [translate]
  intro g h p
  simp [translate,add_assoc,add_comm g h]

theorem free (p : Space) {g : Group2} : translate g p = p ↔ g = 0 := by
  cases p
  simp [translate]

theorem fibers (p q : Space) : p.1 = q.1 ↔ ∃! g, translate g p = q := by
  constructor
  · intro hp
    refine ⟨q.2-p.2,Prod.ext hp (add_sub_cancel ..),fun a ha => ?_⟩
    have hh : p.2+a = q.2 := congrArg Prod.snd ha
    rw [← hh,add_sub_cancel_left]
  rintro ⟨_,rfl,_⟩
  rfl

theorem tangent (a : Lift) (x y : ℝ) :
    point (a+(0,x,y)) = translate (fiber x y) (point a) ∧
      HasFDerivAt (fun r : Lift => r+(0,x,y)) (ContinuousLinearMap.id ℝ Lift) a := by
  refine ⟨?_,(hasFDerivAt_id a).add_const _⟩
  simp [point,base,fiber,translate,Prod.mk_add_mk]

theorem onto (p : Space) : ∃ a, point a = p := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective p.2.1
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective p.2.2
  exact ⟨(x,a,b),Prod.ext hx (Prod.ext ha hb)⟩

theorem charts : IsLocalHomeomorph point := by
  rintro ⟨a,x,y⟩
  obtain ⟨e,he,ee⟩ := circles.1.isLocalHomeomorph a
  obtain ⟨f,hf,ef⟩ := circles.2.1.isLocalHomeomorph x
  obtain ⟨g,hg,eg⟩ := circles.2.1.isLocalHomeomorph y
  refine ⟨e.prod (f.prod g),⟨he,hf,hg⟩,?_⟩
  funext t
  exact Prod.ext (congrFun ee t.1)
    (Prod.ext (congrFun ef t.2.1) (congrFun eg t.2.2))

theorem modulo (x y : ℝ) : base x = base y ↔ ∃ k : ℤ, y = x+k*L := by
  rw [eq_comm,← sub_eq_zero]
  unfold base
  rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  exact exists_congr fun k => by constructor <;> intro <;> linarith

end
end Tidal.Torus
