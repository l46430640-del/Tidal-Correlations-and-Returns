import Tidal.Collar.Base

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Takeoff Realize LocalWave
open scoped ContDiff ENat
variable {a b : Piece} {x A r C : ℝ} {m k : ℕ} {w : Wave}
variable {f g η : ℝ → ℝ}

def blend (η f g : ℝ → ℝ) := g + η*(f-g)

theorem smooth_blend (hη : ContDiffAt ℝ ∞ η x) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (blend η f g) x :=
  hg.add (hη.mul (hf.sub hg))

theorem right (hη : η =ᶠ[𝓝 x] fun _ => 0) (f g : ℝ → ℝ) :
    blend η f g =ᶠ[𝓝 x] g := by
  filter_upwards [hη] with y hy
  simp [blend,hy]

theorem left (hη : η =ᶠ[𝓝 x] fun _ => 1) (f g : ℝ → ℝ) :
    blend η f g =ᶠ[𝓝 x] f := by
  filter_upwards [hη] with y hy
  simp [blend,hy]

namespace Piece

def solve (n d w f F : ℝ → ℝ) := fun x =>
  -n x * (2*deriv d x + w x*deriv f x) / F x

def join (η : ℝ → ℝ) (a b : Piece) : Piece :=
  let f := blend η (a.p .f) (b.p .f)
  let w := blend η (a.p .w) (b.p .w)
  let n := blend η (a.p .n) (b.p .n)
  let d := blend η a.d b.d
  let q := blend η a.q b.q
  let F := deriv q
  ⟨fun j => match j with
    | .f => f
    | .w => w
    | .n => n
    | .M => solve n d w f F
    | .F => F, d, q⟩

theorem join_valid (ha : Valid a x) (hb : Valid b x) (hη : ContDiffAt ℝ ∞ η x)
    (hn : 0 < (join η a b).p .n x) (hF : (join η a b).p .F x ≠ 0) :
    Valid (join η a b) x := by
  have hs j := smooth_blend hη (ha.smooth j) (hb.smooth j)
  have hd := smooth_blend hη ha.twist hb.twist
  have hq := smooth_blend hη ha.potential hb.potential
  refine ⟨?_,hd,hq,hn,rfl,?_⟩
  · intro j
    cases j with
    | f => exact hs .f
    | n => exact hs .n
    | w => exact hs .w
    | F => exact hq.derivWithin (by simp)
    | M =>
      exact ((hs .n).neg.mul ((contDiffAt_const.mul (hd.derivWithin (by simp))).add
        ((hs .w).mul ((hs .f).derivWithin (by simp))))).div (hq.derivWithin (by simp)) hF
  · simp only [constraint,join,solve] at hF ⊢
    rw [mul_div_cancel₀ _ hF]
    ring

theorem Valid.recover (h : Valid a x) (hF : a.p .F x ≠ 0) :
    solve (a.p .n) a.d (a.p .w) (a.p .f) (a.p .F) x = a.p .M x := by
  have hz := h.zero
  unfold constraint at hz
  rw [solve,div_eq_iff hF]; linarith only [hz]

def Same (a b : Piece) (x : ℝ) :=
  (∀ j, a.p j x = b.p j x) ∧ a.d x = b.d x ∧ a.q x = b.q x

theorem unchanged {u : Piece} (hu : Valid u x) (hn : (join η a b).p .F x ≠ 0)
    (hp : ∀ j, blend η (a.p j) (b.p j) =ᶠ[𝓝 x] u.p j)
    (hd : blend η a.d b.d =ᶠ[𝓝 x] u.d) (hq : blend η a.q b.q =ᶠ[𝓝 x] u.q) :
    (join η a b).Same u x := by
  have he := hq.deriv_eq.trans hu.exact
  refine ⟨fun j => ?_,hd.self_of_nhds,hq.self_of_nhds⟩
  cases j with
  | f => exact (hp .f).self_of_nhds
  | n => exact (hp .n).self_of_nhds
  | w => exact (hp .w).self_of_nhds
  | F => exact he
  | M =>
    simp only [join,solve] at hn ⊢
    rw [he] at hn
    rw [he,(hp .n).self_of_nhds,(hp .w).self_of_nhds,(hp .f).deriv_eq,hd.deriv_eq]
    exact hu.recover hn

theorem core (ha : Valid a x) (hn : (join η a b).p .F x ≠ 0)
    (h : η =ᶠ[𝓝 x] fun _ => 1) : (join η a b).Same a x :=
  unchanged ha hn (fun _ => left h _ _) (left h _ _) (left h _ _)

theorem exterior (hb : Valid b x) (hn : (join η a b).p .F x ≠ 0)
    (h : η =ᶠ[𝓝 x] fun _ => 0) : (join η a b).Same b x :=
  unchanged hb hn (fun _ => right h _ _) (right h _ _) (right h _ _)

end Piece

end
end Tidal.Collar
