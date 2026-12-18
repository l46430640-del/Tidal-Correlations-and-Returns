import Tidal.Rigidity.Ideal

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical

/-! Independence of two differentials at one point propagates
to an open dense set. At the test point we need three ordinary
one-variable derivatives. -/

def Rank (U : Set Base) (f g : FieldOn) :=
  ∃ V ⊆ U, IsOpen V ∧ U ⊆ closure V ∧
    ∀ x ∈ V, LinearIndependent ℝ ![fderiv ℝ f x,fderiv ℝ g x]

variable {U : Set Base} {A : Collection} {f g : FieldOn} {x y : Base}

theorem Rank.congr {p q : FieldOn} (h : Rank U f g) (ho : IsOpen U)
    (hp : EqOn p f U) (hq : EqOn q g U) : Rank U p q := by
  obtain ⟨V,hv,hv',hc,he⟩ := h
  refine ⟨V,hv,hv',hc,?_⟩
  intro x hx
  rw [(hp.eventuallyEq_of_mem (ho.mem_nhds (hv hx))).fderiv_eq,
    (hq.eventuallyEq_of_mem (ho.mem_nhds (hv hx))).fderiv_eq]
  exact he x hx

def dx (f : FieldOn) (x : Base) := fderiv ℝ f x (1,0)
def dy (f : FieldOn) (x : Base) := fderiv ℝ f x (0,1)
def wedge (f g : FieldOn) (x : Base) := dx f x * dy g x-dy f x * dx g x

theorem independent (h : wedge f g x ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ f x,fderiv ℝ g x] := by
  rw [LinearIndependent.pair_iff]
  intro a b he
  have eq (z : Base) : a*fderiv ℝ f x z+b*fderiv ℝ g x z = 0 :=
    congrArg (fun L : Base →L[ℝ] ℝ => L z) he
  constructor
  · apply (mul_eq_zero.mp (show a*wedge f g x = 0 from ?_)).resolve_right h
    unfold wedge dx dy
    linear_combination fderiv ℝ g x (0,1)*eq (1,0) - fderiv ℝ g x (1,0)*eq (0,1)
  apply (mul_eq_zero.mp (show b*wedge f g x = 0 from ?_)).resolve_right h
  unfold wedge dx dy
  linear_combination fderiv ℝ f x (1,0)*eq (0,1) - fderiv ℝ f x (0,1)*eq (1,0)

theorem Closed.wedge_rep (h : Closed U A f) (k : Closed U A g) :
    ∃ r ∈ A, EqOn r (wedge f g) U := by
  have he {f} (h : Closed U A f) (w : Base) :
      ∃ g ∈ A, ∀ x ∈ U, g x = fderiv ℝ f x w := by
    obtain ⟨a,ha,hx⟩ := h w
    refine ⟨_,ha,?_⟩
    intro x hu
    obtain ⟨L,hl,he⟩ := hx x hu
    rw [hl.fderiv,he]
  obtain ⟨p,hp,hp'⟩ := he h (1,0)
  obtain ⟨q,hq,hq'⟩ := he h (0,1)
  obtain ⟨r,hr,hr'⟩ := he k (1,0)
  obtain ⟨s,hs,hs'⟩ := he k (0,1)
  exact ⟨_,A.sub_mem (A.mul_mem hp hs) (A.mul_mem hq hr),fun x hx =>
    congrArg₂ (· - ·) (congrArg₂ (· * ·) (hp' x hx) (hs' x hx))
      (congrArg₂ (· * ·) (hq' x hx) (hr' x hx))⟩

theorem nonzero (h : Stable U A) (fg : A.FG) (ho : IsOpen U) (hu : Convex ℝ U)
    (hf : Closed U A f) (hg : Closed U A g) (hy : y ∈ U) (hw : wedge f g y ≠ 0) :
    Rank U f g := by
  obtain ⟨r,hr,he⟩ := hf.wedge_rep hg
  refine ⟨U ∩ {x | r x ≠ 0},inter_subset_left,?_,?_,fun z hz =>
    independent (fun hh => hz.2 ((he hz.1).trans hh))⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hz'⟩
    exact inter_mem (ho.mem_nhds hz) ((h _ hr).continuous hz |>.eventually_ne hz')
  intro z hz
  rw [mem_closure_iff_frequently]
  intro hh
  apply hw
  rw [← he hy]
  refine propagate h fg ho hu hz hy hr ?_
  filter_upwards [ho.mem_nhds hz,hh] with v hv hv' using not_not.mp fun hn => hv' ⟨hv,hn⟩

theorem time {t u d : ℝ} (h : Closed U A f) (hx : (t,u) ∈ U)
    (hd : HasDerivAt (fun v => f (v,u)) d t) : dx f (t,u) = d := by
  obtain ⟨_,_,he⟩ := h 0
  obtain ⟨L,hl,_⟩ := he _ hx
  rw [dx,hl.fderiv]
  exact hd.unique (hl.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ u))) |>.symm

theorem angle {t u d : ℝ} (h : Closed U A f) (hx : (t,u) ∈ U)
    (hd : HasDerivAt (fun v => f (t,v)) d u) : dy f (t,u) = d := by
  obtain ⟨_,_,he⟩ := h 0
  obtain ⟨L,hl,_⟩ := he _ hx
  rw [dy,hl.fderiv]
  exact hd.unique (hl.comp_hasDerivAt u ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' u))) |>.symm

end
end Tidal.Rigidity
