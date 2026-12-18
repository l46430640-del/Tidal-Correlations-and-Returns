import Tidal.Domain.Signal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

/-! Ordinary partial derivatives in the open areal cylinder.
The areal equations and initial data use R, not -log R. -/

abbrev Point := ℝ × ℝ
abbrev Scalar := Point → ℝ

def diff (v : Point) (f : Scalar) (p : Point) := fderiv ℝ f p v

abbrev rad := diff (1,0)
abbrev ang := diff (0,1)

structure Regular (L : ℝ) (f : Scalar) : Prop where
  smooth : ∀ {p : Point}, 0 < p.1 → ContDiffAt ℝ ∞ f p
  period : ∀ {R : ℝ}, 0 < R → Function.Periodic (fun x => f (R,x)) L

variable {L R x : ℝ} {f : Scalar} {p : Point}

theorem Regular.d (h : Regular L f) (hp : 0 < p.1) : DifferentiableAt ℝ f p :=
  (h.smooth hp).differentiableAt (by simp)

theorem mixed (h : ContDiffAt ℝ ∞ f p) (u v : Point) :
    diff u (diff v f) p = diff v (diff u f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold diff
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const u)]
  simpa using h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) u v

theorem along (h : DifferentiableAt ℝ f p) {t : ℝ} {g : ℝ → Point} {v : Point}
    (hg : HasDerivAt g v t) (he : g t = p) :
    HasDerivAt (fun s => f (g s)) (diff v f p) t := by
  subst p
  exact h.hasFDerivAt.comp_hasDerivAt t hg

theorem Regular.partial (h : Regular L f) (v : Point) : Regular L (diff v f) := by
  constructor
  · intro p hp
    exact ((h.smooth hp).fderiv_right (by simp)).clm_apply contDiffAt_const
  · intro R hR x
    have hd (x : ℝ) : HasDerivAt (fun s : ℝ => (R+s*v.1,x+s*v.2)) v 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add R).prodMk
        (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add x)
    have h₁ := along (h.d (p := (R,x)) hR) (hd x) (by simp)
    have h₂ := along (h.d (p := (R,x+L)) hR) (hd (x+L)) (by simp)
    apply h₂.unique
    apply h₁.congr_of_eventuallyEq
    have ht : Continuous (fun s : ℝ => R+s*v.1) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds (show 0 < R+0*v.1 by simpa))]
      with s hs
    rw [add_right_comm x L]
    exact h.period hs _

theorem radial (hf : DifferentiableAt ℝ f (R,x)) :
    HasDerivAt (fun s => f (s,x)) (rad f (R,x)) R :=
  along hf ((hasDerivAt_id' R).prodMk (hasDerivAt_const R x)) rfl

theorem angular (hf : DifferentiableAt ℝ f (R,x)) :
    HasDerivAt (fun s => f (R,s)) (ang f (R,x)) x :=
  along hf ((hasDerivAt_const x R).prodMk (hasDerivAt_id' x)) rfl

theorem motion (hf : DifferentiableAt ℝ f p) {a b t : ℝ} {r θ : ℝ → ℝ}
    (hr : HasDerivAt r a t) (hθ : HasDerivAt θ b t) (he : (r t,θ t) = p) :
    HasDerivAt (fun s => f (r s,θ s)) (a*rad f p+b*ang f p) t := by
  have h := along hf (hr.prodMk hθ) he
  convert! h using 1
  unfold rad ang diff
  rw [show (a,b) = a • ((1,0) : Point) + b • ((0,1) : Point) by simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end
end Tidal.Weaver
