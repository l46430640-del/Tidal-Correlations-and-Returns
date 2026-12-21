import Tidal.Collar.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

namespace Compatible
variable (h : Compatible b k a r) (δ : ℝ)
include h

theorem direct (j : Field) :
    Close b k k (fun i => blend (collar δ (b.w i)) ((a i).p j) ((r i).p j))
      (fun i => (r i).p j) :=
  blend_close (rescale _ _ _) (h.model.profiles j) (h.original.profiles j)
    (h.jets.mono fun _ hi => hi.prescribed j)

theorem change_f :
    Close b k k (fun i => (spliced b δ a r i).p .f) (fun i => (r i).p .f) :=
  h.direct δ .f

theorem change_n :
    Close b k k (fun i => (spliced b δ a r i).p .n) (fun i => (r i).p .n) :=
  h.direct δ .n

theorem change_w :
    Close b k k (fun i => (spliced b δ a r i).p .w) (fun i => (r i).p .w) :=
  h.direct δ .w

theorem twist :
    Close b k k (fun i => (spliced b δ a r i).d) (fun i => (r i).d) :=
  blend_close (rescale _ _ _) h.model.twist h.original.twist (h.jets.mono fun _ hi => hi.twist)

theorem potential :
    Close b (k+1) (k+1) (fun i => (spliced b δ a r i).q) (fun i => (r i).q) :=
  blend_close (rescale _ _ _) h.model.potential h.original.potential
    (h.jets.mono fun _ hi => hi.potential)

theorem change_F :
    Close b k k (fun i => (spliced b δ a r i).p .F) (fun i => (r i).p .F) := by
  apply ((h.potential δ).deriv h.original.potential.deriv.basic).congr
  · exact .of_forall fun _ _ _ => .rfl
  · exact h.original.good.mono fun _ hi x hx => (hi x hx).mono fun _ hy => hy.exact.symm

theorem positive (hk : 0 < k) :
    Positive b (fun i => (spliced b δ a r i).p .n) := h.n.keep hk (h.change_n δ).diff

theorem apart (hk : 0 < k) :
    Apart b (fun i => (spliced b δ a r i).p .F) := h.F.keep hk (h.change_F δ).diff

theorem valid (hk : 0 < k) : On b (fun i x => (spliced b δ a r i).Valid x) :=
  ((h.model.valid.and h.original.valid).and
    ((h.positive δ hk).pos.and (h.apart δ hk).ne)).mono fun _ hi x hx =>
    Piece.join_valid (hi.1.1 x hx) (hi.1.2 x hx) (collar_smooth _ _).contDiffAt
      (hi.2.1 x hx) (hi.2.2 x hx)

end Compatible

end
end Tidal.Collar
