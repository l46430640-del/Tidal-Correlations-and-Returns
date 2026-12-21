import Tidal.Collar.Cutoff

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize

theorem Ordinary.primitive (hg : Ordinary b k g)
    (hf : On b (fun i x => ContDiffAt ℝ ∞ (f i) x ∧ _root_.deriv (f i) =ᶠ[𝓝 x] g i))
    (hz : Bounds.Bounded b.s (fun i => f i 0)) : Ordinary b (k+1) f := by
  obtain ⟨C,hC,he⟩ := hg
  obtain ⟨p,hp⟩ := hz
  refine ⟨_,hC.add (power_bound _ p),?_⟩
  unfold On at *
  filter_upwards [he,hf,hp,b.unit] with i hi hu hv hm x hx
  have hd t ht : Control 1 k t (_root_.deriv (f i)) (C i) :=
    (hi t ht).cong (hu t ht).2
  refine Control.up (hu _ hx).1 ?_ ?_
  · have ht := Weighted.mvt hx (fun t h => (hu t h).1.differentiableAt (by simp))
      (fun t h => (hd t h).value)
    rw [Real.norm_eq_abs] at hv
    have hle := ht.trans (mul_le_of_le_one_right (hi x hx).nonneg hm)
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hle) |>.trans
      (add_le_add_right hv _)
  · rw [unit]
    exact (hd _ hx).mono (le_add_of_nonneg_right (b.s.pos _ _).le)

structure Data (b : Window α) (k : ℕ) (a : α → Piece) : Prop where
  good : On b (fun i x => ∀ᶠ y in 𝓝 x, (a i).Valid y)
  profiles : ∀ j, Ordinary b k (fun i => (a i).p j)
  twist : Ordinary b k (fun i => (a i).d)
  center : Bounds.Bounded b.s (fun i => (a i).q 0)

variable {a r : α → Piece}

theorem Data.potential (h : Data b k a) : Ordinary b (k+1) (fun i => (a i).q) :=
  (h.profiles .F).primitive (h.good.mono fun _ hi _ hx =>
    ⟨(hi _ hx).self_of_nhds.potential,(hi _ hx).mono fun _ hv => hv.exact⟩) h.center

theorem Data.valid (h : Data b k a) : On b (fun i x => (a i).Valid x) :=
  h.good.mono fun _ hi x hx => (hi x hx).self_of_nhds

theorem Close.congr (h : Close b d k f g) (hf : On b (fun i x => u i =ᶠ[𝓝 x] f i))
    (hg : On b (fun i x => v i =ᶠ[𝓝 x] g i)) : Close b d k u v :=
  ⟨h.ref.congr hg,h.diff.congr ((hf.and hg).mono fun _ hi x hx =>
    (hi.1 x hx).sub (hi.2 x hx))⟩

structure Compatible (b : Window α) (k : ℕ) (a r : α → Piece) : Prop where
  model : Data b k a
  original : Data b k r
  n : Positive b (fun i => (r i).p .n)
  F : Apart b (fun i => (r i).p .F)
  jets : ∀ᶠ i in b.s.l, Piece.Full k (a i) (r i)

def spliced (b : Window α) (δ : ℝ) (a r : α → Piece) (i : α) : Piece :=
  Piece.join (collar δ (b.w i)) (a i) (r i)

end
end Tidal.Collar
