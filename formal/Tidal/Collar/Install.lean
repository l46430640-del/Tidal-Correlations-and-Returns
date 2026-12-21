import Tidal.Collar.Grid

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Realize Takeoff Weighted
open scoped ContDiff ENat
variable {a r p d : Piece} {x y z A B w δ P : ℝ} {k : ℕ}
variable {ι : Type*} {u : ι → ℝ} {f : ι → Piece}

theorem Piece.ext {a p : Piece} (h : ∀ x, a.Same p x) : a = p := by
  obtain ⟨_,_,_⟩ := a
  obtain ⟨_,_,_⟩ := p
  congr 1
  · exact funext fun j => funext fun x => (h x).1 j
  · exact funext fun x => (h x).2.1
  · exact funext fun x => (h x).2.2

theorem Piece.Germ.move (h : a.Germ r (x+z)) : (a.move z).Germ (r.move z) x :=
  (continuous_id'.add (continuous_const (y := z))).continuousAt.eventually h

theorem Piece.loop (h : r.move P = r) : Function.Periodic r.move P :=
  fun x => by rw [← Piece.move_add,h]

theorem Grid.loop (h : Grid w u) (hr : r.move P = r)
    (e : ι ≃ ι) (he : ∀ i, u (e i) = u i + P) (hf : ∀ i, f (e i) = f i) :
    (install w u f r).move P = install w u f r := by
  refine Piece.ext fun x => ?_
  have hm i : inside w u (x+P) (e i) ↔ inside w u x i := by
    simp only [inside,he,add_sub_add_right_eq_sub]
  by_cases hx : ∃ i, inside w u x i
  · obtain ⟨i,hi⟩ := hx
    have hu := h.apply ((hm i).mpr hi) f r
    change ((install w u f r).move P).Same (((f (e i)).move (-u (e i))).move P) x at hu
    rw [Piece.move_add,he,hf,show P + -(u i + P) = -u i by ring] at hu
    exact hu.trans (h.apply hi f r).symm
  · have ht : ¬ ∃ i, inside w u (x+P) i := by
      rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      exact hx ⟨i,(hm i).mp hi⟩
    have hu : ((install w u f r).move P).Same (r.move P) x := idle f r ht
    rw [hr] at hu
    exact hu.trans (idle f r hx).symm

structure Fitted (A w δ B : ℝ) (k : ℕ) (u : ι → ℝ) (a : ι → Piece) (r : Piece)
    (f : ι → Piece) : Prop extends Grid w u where
  valid : ∀ x, r.Valid x
  nonneg : 0 ≤ B
  fraction : 0 < δ
  patch : ∀ i, Patch A w δ B k (a i) (r.move (u i)) (f i)

namespace Fitted
variable {a : ι → Piece} (h : Fitted A w δ B k u a r f)
include h

theorem outside (hx : ¬ ∃ i, inside w u x i) : (install w u f r).Germ r x := by
  refine h.toGrid.exterior hx fun i hi => ?_
  have he : (f i).Germ (r.move (u i)) (x + -u i) := (h.patch i).edge _ hi
  simpa only [Piece.move_add,neg_add_cancel,Piece.move_zero] using Piece.Germ.move he

theorem whole (x : ℝ) : (install w u f r).Valid x ∧ Cost A w B k (install w u f r) r x := by
  by_cases hx : ∃ i, inside w u x i
  · obtain ⟨i,hi⟩ := hx
    have he := h.toGrid.interior hi f r
    have hh : |x + -u i| ≤ w := le_of_lt hi
    have hc := ((h.patch i).cost _ hh).move (z := -u i) (x := x)
    rw [Piece.move_add,neg_add_cancel,Piece.move_zero] at hc
    exact ⟨he.valid ((h.patch i).valid _ hh).move,hc.cong he (r.germ _)⟩
  · exact ⟨(h.outside hx).valid (h.valid x),
      (Cost.self h.nonneg h.pos.le k x A r).cong (h.outside hx) (r.germ _)⟩

theorem model {i : ι} (hx : |x-u i| ≤ (1-δ)*w) :
    (install w u f r).Germ ((a i).move (-u i)) x := by
  have hi : inside w u x i := hx.trans_lt
    (mul_lt_of_lt_one_left h.pos (sub_lt_self _ h.fraction))
  exact (h.toGrid.interior hi f r).trans (Piece.Germ.move ((h.patch i).model _ hx))

end Fitted

end
end Tidal.Collar
