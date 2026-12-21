import Tidal.Landing.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Takeoff Realize LocalWave
open scoped ContDiff ENat

structure Piece where
  p : Profile
  d : ℝ → ℝ
  q : ℝ → ℝ

namespace Piece
variable {a b : Piece} {m k : ℕ} {x : ℝ}

def constraint (a : Piece) (x : ℝ) :=
  a.p .n x * (2*deriv a.d x + a.p .w x * deriv (a.p .f) x) + a.p .F x * a.p .M x

structure Valid (a : Piece) (x : ℝ) : Prop where
  smooth : ∀ j, ContDiffAt ℝ ∞ (a.p j) x
  twist : ContDiffAt ℝ ∞ a.d x
  potential : ContDiffAt ℝ ∞ a.q x
  positive : 0 < a.p .n x
  exact : deriv a.q x = a.p .F x
  zero : constraint a x = 0

def rhs (a : Piece) := fun x =>
  (-1/2:ℝ)*(a.p .w x * deriv (a.p .f) x + (a.p .F x * a.p .M x) / a.p .n x)

theorem Valid.eq (h : a.Valid x) : deriv a.d x = rhs a x := by
  have hn := h.positive
  have he := h.zero
  unfold constraint at he
  unfold rhs
  field_simp
  linarith only [he]

structure Match (m : ℕ) (a b : Piece) : Prop where
  prescribed : ∀ j, Agree 0 m (a.p j) (b.p j)
  center : a.d 0 = b.d 0
  potential : a.q 0 = b.q 0

structure Full (m : ℕ) (a b : Piece) : Prop where
  prescribed : ∀ j, Agree 0 m (a.p j) (b.p j)
  twist : Agree 0 m a.d b.d
  potential : Agree 0 (m+1) a.q b.q

theorem Match.full (h : Match m a b) (ha : ∀ᶠ x in 𝓝 0, a.Valid x)
    (hb : ∀ᶠ x in 𝓝 0, b.Valid x) : Full m a b := by
  have ha' := ha.self_of_nhds
  have hb' := hb.self_of_nhds
  refine ⟨h.prescribed,?_,Agree.lift ha'.potential hb'.potential h.potential
    ((h.prescribed .F).congr (ha.mono fun _ h => h.exact) (hb.mono fun _ h => h.exact))⟩
  cases m with
  | zero => exact ⟨ha'.twist,hb'.twist,by simp⟩
  | succ m =>
    refine Agree.lift ha'.twist hb'.twist h.center ?_
    have hh := h.prescribed
    have he : Agree 0 m (rhs a) (rhs b) :=
      (Agree.refl (contDiffAt_const (c := (-1/2:ℝ))) m).mul
        ((((hh .w).mono m.le_succ).mul (hh .f).lower).add
          ((((hh .F).mul (hh .M)).div (hh .n) ha'.positive.ne' (Nat.succ_pos m)).mono m.le_succ))
    exact he.congr (ha.mono fun _ h => h.eq) (hb.mono fun _ h => h.eq)

end Piece

end
end Tidal.Collar
