import Tidal.Collar.Vanishing
import Tidal.Collar.Stitch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

namespace Piece

def combo (a : Piece) (x : ℝ) := 2*deriv a.d x + a.p .w x * deriv (a.p .f) x

def paired (a r : Piece) (x : ℝ) :=
  2*(a.d x-r.d x)+r.p .w x * (a.p .f x-r.p .f x)

def cross (a r : Piece) (x : ℝ) :=
  deriv (r.p .w) x * (a.p .f x - r.p .f x) -
  (a.p .w x - r.p .w x) * deriv (a.p .f) x

variable {u v : Piece} {x : ℝ}

theorem Valid.combo_eq (h : u.Valid x) :
    u.combo x = -1 * ((u.p .F x * u.p .M x) / u.p .n x) := by
  have hn := h.positive
  have he := h.zero
  unfold constraint at he
  unfold combo
  field_simp
  linarith only [he]

theorem Valid.paired_deriv (hu : u.Valid x) (hv : v.Valid x) :
    deriv (paired u v) x = (u.combo x - v.combo x) + cross u v x := by
  have he := ((((hu.twist.differentiableAt (by simp)).hasDerivAt.sub
    (hv.twist.differentiableAt (by simp)).hasDerivAt).const_mul 2).add
    (((hv.smooth .w).differentiableAt (by simp)).hasDerivAt.mul
      (((hu.smooth .f).differentiableAt (by simp)).hasDerivAt.sub
        ((hv.smooth .f).differentiableAt (by simp)).hasDerivAt)))
  refine he.deriv.trans ?_
  simp only [Pi.sub_apply,combo,cross]; ring

theorem join_paired (η : ℝ → ℝ) (u v : Piece) :
    paired (join η u v) v = η * paired u v := by
  funext x
  simp only [paired,join,blend,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring

end Piece

theorem cross_bound (hf : Close b (k+1) (k+1) (fun i => (a i).p .f) (fun i => (r i).p .f))
    (hw : Close b (k+1) (k+1) (fun i => (a i).p .w) (fun i => (r i).p .w))
    (hr : Data b (k+1) r) :
    Sized b (k+1) k (fun i => Piece.cross (a i) (r i)) := by
  have ha := hf.deriv (hr.profiles .f).deriv.basic
  exact (((hr.profiles .w).deriv.basic).mul_left (hf.diff.lower k.le_succ)).sub
    ((hw.diff.lower k.le_succ).mul_zero ha.test)

theorem compensate (ha : On b (fun i x => ∀ᶠ y in 𝓝 x, (a i).Valid y))
    (hr : On b (fun i x => ∀ᶠ y in 𝓝 x, (r i).Valid y))
    (he : Sized b d k (fun i => Piece.cross (a i) (r i))) :
    Sized b d k (fun i => deriv (Piece.paired (a i) (r i))) ↔
      Sized b d k ((fun i => (a i).combo) - (fun i => (r i).combo)) := by
  constructor
  · intro hh
    apply (hh.sub he).congr
    refine (ha.and hr).mono fun _ hi x hx => ?_
    filter_upwards [hi.1 x hx,hi.2 x hx] with y hy hv
    simp only [Pi.sub_apply,hy.paired_deriv hv,add_sub_cancel_right]
  · intro hh
    apply (hh.add he).congr
    refine (ha.and hr).mono fun _ hi x hx => ?_
    filter_upwards [hi.1 x hx,hi.2 x hx] with y hy hv
    exact hy.paired_deriv hv

namespace Compatible
variable (h : Compatible b (k+1) a r)
include h

theorem initial (j : Field) :
    Close b (k+1) (k+1) (fun i => (a i).p j) (fun i => (r i).p j) :=
  ⟨(h.original.profiles j).basic,(h.model.profiles j).contact (h.original.profiles j)
    (h.jets.mono fun _ hi => hi.prescribed j)⟩

theorem combo :
    Close b (k+1) (k+1) (fun i => (a i).combo) (fun i => (r i).combo) := by
  apply ((((h.initial .F).mul (h.initial .M)).div (h.initial .n)
    (Nat.succ_pos _) h.n.apart).scale (-1)).congr
  · exact h.model.good.mono fun _ hi x hx => (hi x hx).mono fun _ hv => hv.combo_eq
  · exact h.original.good.mono fun _ hi x hx => (hi x hx).mono fun _ hv => hv.combo_eq

theorem extra :
    Sized b (k+2) (k+1) (fun i => Piece.paired (a i) (r i)) := by
  have hc := cross_bound (h.initial .f) (h.initial .w) h.original
  apply integrate ((compensate h.model.good h.original.good hc).mpr (h.combo.diff.lower k.le_succ))
  · refine (h.model.valid.and h.original.valid).mono fun _ hi x hx => ?_
    have ha := hi.1 x hx
    have hr := hi.2 x hx
    exact (contDiffAt_const.mul (ha.twist.sub hr.twist)).add
      ((hr.smooth .w).mul ((ha.smooth .f).sub (hr.smooth .f)))
  · filter_upwards [h.jets] with i hi
    have hd := hi.twist.equal 0 (Nat.succ_pos _)
    have hf := (hi.prescribed .f).equal 0 (Nat.succ_pos _)
    simp only [iteratedDeriv_zero] at hd hf
    simp [Piece.paired,hd,hf]

end Compatible

end
end Tidal.Collar
