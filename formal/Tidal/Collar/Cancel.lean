import Tidal.Collar.Compensation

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
variable (h : Compatible b (k+1) a r) (δ : ℝ)
include h

theorem near_join : On b (fun i x => ∀ᶠ y in 𝓝 x, (spliced b δ a r i).Valid y) := by
  have hn := Nat.succ_pos k
  refine ((h.model.good.and h.original.good).and
    ((h.valid δ hn).and (h.apart δ hn).ne)).mono fun _ hi x hx => ?_
  have hv := hi.2.1 x hx
  filter_upwards [hi.1.1 x hx,hi.1.2 x hx,
    (hv.smooth .n).continuousAt.eventually (lt_mem_nhds hv.positive),
    (hv.smooth .F).continuousAt.eventually_ne (hi.2.2 x hx)] with y ha hr hp he
  exact Piece.join_valid ha hr (collar_smooth _ _).contDiffAt hp he

theorem combined :
    Close b (k+1) k (fun i => (spliced b δ a r i).combo) (fun i => (r i).combo) := by
  have he := cross_bound (h.change_f δ) (h.change_w δ) h.original
  refine ⟨h.combo.ref.lower k.le_succ,(compensate (h.near_join δ) h.original.good he).mp ?_⟩
  have hg : (fun i => Piece.paired (spliced b δ a r i) (r i)) =
      (fun i => collar δ (b.w i)) * (fun i => Piece.paired (a i) (r i)) :=
    funext fun _ => Piece.join_paired _ _ _
  simp_rw [congrFun hg]
  exact ((rescale δ b (k+1)).mul_left h.extra).deriv

/-- No derivative is lost in solving the momentum constraint.
The combination hit by the derivative of the cutoff is one order smaller. -/
theorem change_M :
    Close b (k+1) k (fun i => (spliced b δ a r i).p .M) (fun i => (r i).p .M) := by
  have hn := (h.change_n δ).lower k.le_succ
  have hF := (h.change_F δ).lower k.le_succ
  have he := (((hn.scale (-1)).mul (h.combined δ)).div hF (Nat.succ_pos _) h.F)
  simp only [neg_one_mul] at he
  apply he.congr
  · exact .of_forall fun _ _ _ => .rfl
  · refine (h.original.good.and h.F.ne).mono fun _ hi x hx => ?_
    have hv := hi.1 x hx
    filter_upwards [hv,(hv.self_of_nhds.smooth .F).continuousAt.eventually_ne
      (hi.2 x hx)] with y hy hne
    exact (hy.recover hne).symm

end Compatible

theorem Close.fast {z : α → ℝ} (h : Close b d k f g)
    (hz : ∀ᶠ i in b.s.l, |z i| ≤ b.w i) :
    Close b (d+1) k (fun i x => z i*f i x) (fun i x => z i*g i x) := by
  refine ⟨(h.ref.tiny_factor hz).relax (by decide),?_⟩
  have he := h.diff.tiny_factor hz
  simp only [Pi.sub_apply,mul_sub] at he
  exact he

end
end Tidal.Collar
