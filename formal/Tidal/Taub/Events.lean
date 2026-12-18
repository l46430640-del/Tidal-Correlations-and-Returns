import Tidal.Taub.Transition

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

open Tides Pencil

namespace Transition
variable {m : Profile} {q k a b : ℝ} (e : Transition m q k a b)
include e

theorem tests (u : ℝ) :
    (passage (m.state u) ↔ m.y u = Pencil.center a b a) ∧
    (finish (m.state u) ↔ m.y u = Pencil.center a b b) := by
  have ht := Cuts.classify_pulse e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u) (e.nz u)
  rw [passage,finish,e.S_eq,ht.1,ht.2.1]
  have hb := e.positive
  have hu : 0 < 1-2*m.y u := by linarith only [(e.bounds u).2,e.small]
  have ha := e.sizes.1
  have hh := e.sizes.2
  change (Cuts.side a b (m.y u) = a/b ↔ _) ∧ (Cuts.side a b (m.y u) = 1 ↔ _)
  rw [Cuts.side,Pencil.center,Pencil.center,div_eq_div_iff (by positivity) hb.ne',
    div_eq_iff (by positivity),eq_div_iff ha.ne',eq_div_iff hh.ne']
  constructor
  · constructor
    · intro h
      apply mul_left_cancel₀ hb.ne'
      linarith only [h]
    intro h
    linarith only [congrArg (b*·) h]
  constructor <;> intro h <;> linarith only [h]

theorem passage_unique : ∃! u, passage (m.state u) := by
  simp only [(e.tests _).1]
  exact e.onto ⟨(neg_neg_of_pos e.radius).trans e.centers.1,e.centers.2.1⟩

theorem era_unique (hq : q < 2) : ∃! u, finish (m.state u) := by
  simp only [(e.tests _).2]
  exact e.onto ⟨(neg_neg_of_pos e.radius).trans (e.centers.1.trans e.centers.2.2),
    e.end_era hq⟩

theorem height_bound {u : ℝ} (h : finish (m.state u)) : q < 2 := by
  obtain ⟨_,_,hx,hy,hi,_⟩ := Cuts.geometry e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u)
  have he := (Cuts.classify_pulse e.positive (e.gaps.1.trans e.gaps.2) e.sum
    (e.norm u) (e.nz u)).2.1.mp (by rw [← e.S_eq]; exact h)
  apply e.half.mp
  rw [← e.ratio,← hx]
  refine Cuts.era_range ?_ (hy.trans he)
  rw [hi]
  have hc := e.gaps.1.trans e.gaps.2
  have hl : 0 < 1-2*(m.Z u).re := by
    change 0 < 1-2*m.y u
    linarith only [(e.bounds u).2,e.small]
  exact div_ne_zero (mul_ne_zero (e.nz u) (sub_pos.mpr hc).ne') (mul_pos e.positive hl).ne'

theorem order {u v : ℝ} (hp : passage (m.state u)) (hf : finish (m.state v)) : u < v := by
  rw [← e.monotone.lt_iff_lt,(e.tests _).1.mp hp,(e.tests _).2.mp hf]
  exact e.centers.2.2

theorem values (u : ℝ) :
    (passage (m.state u) → Tides.S (m.state u) = ↑(Cuts.passage (q^2))) ∧
    (finish (m.state u) → Tides.S (m.state u) = ↑(Cuts.era (q^2))) := by
  obtain ⟨_,_,hx,hy,_,hp⟩ := Cuts.geometry e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u)
  have ht := Cuts.classify_pulse e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u) (e.nz u)
  have hr := hx.trans e.ratio
  have hw : 1 < Cuts.X (Cuts.mu a b (m.Z u)) := by
    rw [hr]
    exact one_lt_pow₀ e.ordered (by decide)
  rw [passage,finish,e.S_eq,ht.1,ht.2.1,hp,← hr]
  exact ⟨fun h => Cuts.passage_value hw (hy.trans (h.trans hx.symm)),
    fun h => Cuts.era_value hw (hy.trans h)⟩

end Transition

end
end Tidal.Taub
