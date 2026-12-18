import Tidal.Scale.Order
import Tidal.Assembly.Copies

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

structure Precision (N : Assembly δ d C σ u S) : Prop where
  fine : Scale.error (u 0) ≤ 1/100000
  chart : Scale.Calibrated (u 0) σ S (Selection.record u)
  readings : ∀ c (l m : S), l ≠ m → ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (a : Axes (N.west l x)) (e : Axes (N.east m y)) (j k : ℕ → Scan.Cut),
    let g := ((N.model c l).world (m.val-l)).g
    let r := Scan.lengths (a.signal g) j
    let s := Scan.lengths (e.signal g) k
    Scale.Order (u 0) |m.val-l| r s ∧ Scale.Order (u 0) |m.val-l| s r

theorem Precision.small (h : N.Precision) : Scale.error (u 0) ≤ 1/32 :=
  h.fine.trans (by norm_num)

theorem Aligned.precision (h : N.Aligned w) (hc : Scale.Calibrated (u 0) σ S (Selection.record u))
    (ht : Scale.error (u 0) ≤ 1/100000) : N.Precision := by
  refine ⟨ht,hc,?_⟩
  intro c l m he x y a e j k
  have z := h.copies c l m x y
  dsimp only
  rw [(z.first.scan a j).2, (z.second.scan e k).2]
  refine ⟨hc.order l.2 m.2 (Subtype.val_injective.ne he), ?_⟩
  rw [abs_sub_comm]
  exact hc.order m.2 l.2 (Subtype.val_injective.ne he.symm)

end Assembly

end
end Tidal.Letter
