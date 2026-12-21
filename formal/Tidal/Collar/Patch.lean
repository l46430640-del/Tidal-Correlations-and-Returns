import Tidal.Collar.Rates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

theorem bundle {ι : Type*} [Finite ι] {F : ι → Family α} {s : ι → ℕ}
    (h : ∀ j, Sized b (s j) k (F j)) :
    ∃ p, On b (fun i x => ∀ j,
      Control (b.w i) k x (F j i) (b.s.size p i * b.w i ^ s j)) := by
  choose p hp using fun j => (h j).bound
  obtain ⟨P,hP⟩ := (finite_range p).exists_le
  refine ⟨P,?_⟩
  unfold On at *
  filter_upwards [eventually_all.mpr hp,b.s.nonneg] with i hi hu x hx j
  exact (hi j x hx).mono (mul_le_mul_of_nonneg_right
    (Scale.mono hu (hP _ (mem_range_self j))) (pow_nonneg (b.pos i).le _))

def Cost (A w B : ℝ) (k : ℕ) (a r : Piece) (x : ℝ) :=
  ∀ j, Control w k x (signal a A j - signal r A j) (B*w^order k j)

structure Patch (A w δ B : ℝ) (k : ℕ) (a r p : Piece) : Prop where
  valid : ∀ x, |x| ≤ w → p.Valid x
  cost : ∀ x, |x| ≤ w → Cost A w B k p r x
  model : ∀ x, |x| ≤ (1-δ)*w → ∀ᶠ y in 𝓝 x, p.Same a y
  edge : ∀ x, |x| = w → ∀ᶠ y in 𝓝 x, p.Same r y

theorem Matching.patch {A : α → ℝ} (h : Matching b (k+1) A a r)
    (hm : ∀ᶠ i in b.s.l, Real.exp (-A i) ≤ b.w i) (hδ : 0 < δ) :
    ∃ p, ∀ᶠ i in b.s.l, Patch (A i) (b.w i) δ (b.s.size p i) k (a i) (r i)
      (spliced b δ a r i) := by
  obtain ⟨p,hp⟩ := bundle (s := order k) (h.cost hm δ)
  have hc := h.toCompatible
  refine ⟨p,?_⟩
  have hv := hc.valid δ (Nat.succ_pos _)
  have hf := (hc.apart δ (Nat.succ_pos _)).ne
  have hr := hc.original.good
  have ha := hc.model.good
  unfold On at *
  filter_upwards [hp,hv,hf,hr,ha] with i hi hu hn ht hs
  have ne x hx := ((hu x hx).smooth .F).continuousAt.eventually_ne (hn x hx)
  refine ⟨hu,hi,?_,?_⟩
  · intro x hx
    have hw := hx.trans (mul_le_of_le_one_left (b.pos i).le (by linarith))
    filter_upwards [hs x hw,ne x hw,eventually_eventually_nhds.mpr (core hδ (b.pos i) hx)]
      with y hy hy' he
    exact Piece.core hy hy' he
  · intro x hx
    filter_upwards [ht x hx.le,ne x hx.le,eventually_eventually_nhds.mpr (edge hδ (b.pos i) hx.ge)]
      with y hy hy' he
    exact Piece.exterior hy hy' he

theorem unweight {k m d : ℕ} {w x B : ℝ} {f : ℝ → ℝ}
    (h : Control w m x f (B*w^d)) (hw : 0 < w) (hu : w ≤ 1) (hk : k ≤ m) (hd : k ≤ d) :
    Control 1 k x f (B*w^(d-k)) := by
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left h.nonneg (by positivity)
  refine ⟨h.smooth,fun i hi => ?_⟩
  rw [one]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hw.le hu (Nat.sub_le_sub_left hi d)) hb)
  have he := h.bounds i (hi.trans hk)
  rw [jet,abs_mul,abs_of_pos (by positivity : 0 < w^i)] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < w^i)
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (hi.trans hd)]
  exact he

end
end Tidal.Collar
