import Tidal.Matrix.Invariant
import Mathlib.RingTheory.Adjoin.FG

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical
abbrev Base := ℝ × ℝ
abbrev FieldOn := Base → ℝ
abbrev Collection := Subalgebra ℝ FieldOn

/-! A finitely generated differential algebra on a convex
domain has the identity principle. We use this to avoid an
analytic regularity assumption on the radial evolution. -/

def Closed (U : Set Base) (A : Collection) (f : FieldOn) : Prop :=
  ∀ w : Base, ∃ g ∈ A, ∀ x ∈ U, ∃ L : Base →L[ℝ] ℝ, HasFDerivAt f L x ∧ L w = g x

def Stable (U : Set Base) (A : Collection) := ∀ f ∈ A, Closed U A f

variable {U : Set Base} {A : Collection} {f g : FieldOn} {x y : Base}

theorem const_mem (A : Collection) (c : ℝ) : (fun _ => c) ∈ A :=
  A.algebraMap_mem c

namespace Closed

theorem continuous (h : Closed U A f) (hx : x ∈ U) : ContinuousAt f x := by
  obtain ⟨_,_,hd⟩ := h 0
  obtain ⟨_,hh,_⟩ := hd x hx
  exact hh.continuousAt

theorem const (U : Set Base) (A : Collection) (c : ℝ) : Closed U A (fun _ => c) :=
  fun _ => ⟨0,A.zero_mem,fun x _ => ⟨0,hasFDerivAt_const _ x,rfl⟩⟩

theorem add (h : Closed U A f) (k : Closed U A g) : Closed U A (fun x => f x + g x) := by
  intro w
  obtain ⟨a,ha,hx⟩ := h w
  obtain ⟨b,hb,hy⟩ := k w
  refine ⟨a+b,A.add_mem ha hb,?_⟩
  intro x h'
  obtain ⟨L,hl,he⟩ := hx x h'
  obtain ⟨M,hm,hf⟩ := hy x h'
  exact ⟨_,hl.add hm,congrArg₂ (· + ·) he hf⟩

theorem mul (h : Closed U A f) (k : Closed U A g) (hf : f ∈ A) (hg : g ∈ A) :
    Closed U A (fun x => f x * g x) := by
  intro w
  obtain ⟨a,ha,hx⟩ := h w
  obtain ⟨b,hb,hy⟩ := k w
  refine ⟨f*b+g*a,A.add_mem (A.mul_mem hf hb) (A.mul_mem hg ha),?_⟩
  intro x h'
  obtain ⟨L,hl,he⟩ := hx x h'
  obtain ⟨M,hm,hf⟩ := hy x h'
  exact ⟨_,hl.mul hm,by simp [he,hf]⟩

theorem neg (h : Closed U A f) : Closed U A (fun x => -f x) := by
  intro w
  obtain ⟨a,ha,hx⟩ := h w
  refine ⟨-a,A.neg_mem ha,?_⟩
  intro x h'
  obtain ⟨L,hl,he⟩ := hx x h'
  exact ⟨_,hl.neg,congrArg Neg.neg he⟩

theorem sub (h : Closed U A f) (k : Closed U A g) : Closed U A (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : Closed U A f) (hf : ∀ x ∈ U, f x ≠ 0) (hi : (fun x => (f x)⁻¹) ∈ A) :
    Closed U A (fun x => (f x)⁻¹) := by
  intro w
  obtain ⟨a,ha,hx⟩ := h w
  refine ⟨(fun x => -(f x)⁻¹^2 * a x),A.mul_mem (A.neg_mem (A.pow_mem hi 2)) ha,?_⟩
  intro x h'
  obtain ⟨L,hl,he⟩ := hx x h'
  exact ⟨_,(hasDerivAt_inv (hf x h')).comp_hasFDerivAt x hl,by simp [he,inv_pow]⟩

end Closed

theorem generate {s : Set FieldOn}
    (h : ∀ f ∈ s, Closed U (Algebra.adjoin ℝ s) f) : Stable U (Algebra.adjoin ℝ s) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h _ hf
  | algebraMap c => exact Closed.const U _ c
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ hf hg ha hb => exact ha.mul hb hf hg

def vanishing (A : Collection) (x : Base) : Ideal A where
  carrier := {f | ∀ᶠ y in 𝓝 x, f.val y = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg
    exact (Filter.Eventually.and hf hg).mono (fun y h => by
      change f.val y + g.val y = 0
      rw [h.1,h.2,zero_add])
  smul_mem' := by
    intro f g hg
    exact Filter.Eventually.mono hg fun y h => by
      change f.val y*g.val y = 0
      rw [h,mul_zero]

def line (x y : Base) (t : ℝ) := x+t • (y-x)

@[simp] theorem start (x y : Base) : line x y 0 = x := by simp [line]
@[simp] theorem finish (x y : Base) : line x y 1 = y := by simp [line]

theorem slope (x y : Base) (t : ℝ) : HasDerivAt (line x y) (y-x) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)

theorem along (h : Stable U A) (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    (f : A) : ContinuousOn (f.val ∘ line x y) (Icc 0 1) :=
  fun t ht => ((h _ f.property).continuous
    (show line x y t ∈ U from hu.add_smul_sub_mem hx hy ht)).comp (slope x y t).continuousAt |>.continuousWithinAt

theorem derivative (h : Stable U A) (ho : IsOpen U) (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    {f : A} (hf : f ∈ vanishing A x) :
    ∃ g ∈ vanishing A x, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (f.val ∘ line x y) (g.val (line x y t)) t := by
  obtain ⟨g,hg,hg'⟩ := h f.val f.property (y-x)
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · change ∀ᶠ z in 𝓝 x, g z = 0
    change ∀ᶠ z in 𝓝 x, f.val z = 0 at hf
    filter_upwards [ho.mem_nhds hx,hf.eventually_nhds] with z hz hr
    obtain ⟨L,hl,he⟩ := hg' z hz
    have heq : HasFDerivAt f.val (0 : Base →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq hr
    rw [← he,hl.unique heq]
    rfl
  intro t ht
  have hm : line x y t ∈ U := hu.add_smul_sub_mem hx hy ht
  obtain ⟨L,hl,he⟩ := hg' _ hm
  rw [show (⟨g,hg⟩ : A).val = g from rfl,← he]
  exact hl.comp_hasDerivAt t (slope x y t)

end
end Tidal.Rigidity
