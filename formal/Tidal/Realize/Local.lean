import Tidal.Realize.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}
variable {h : Input s A d δ G}
open LocalWave (Wave onRay)

/-- On one closed interval one has the equations for all future times,
bounds on the full spatial jet at A, and an integrable speed majorant. -/
structure LocalModel (d : Vector m) (a q r C : ℝ) (k : ℕ) (w : Wave) : Prop where
  match_data : Realized d (measured w a)
  potential : w.q a 0 = q
  initial : ∀ x, |x| ≤ r → InitialBound w a C k x
  exact : ∀ x, |x| ≤ r → ∀ t ≥ a, w.At a t x
  inverse : ∀ x, |x| ≤ r → ∀ t ≥ a, LocalWave.inverse (w.y t x) ≤ C
  travel : w.Travel a r (C * Real.exp (-a))

theorem LocalModel.shrink {v : Vector m} {a q r C r' C' : ℝ} {w : Wave}
    (l : LocalModel v a q r C k w) (hr : r' ≤ r) (hc : C ≤ C') (hp : 0 ≤ C') :
    LocalModel v a q r' C' k w := by
  have hu x (hx : |x| ≤ r') t ht := (l.inverse x (hx.trans hr) t ht).trans hc
  exact ⟨l.match_data,l.potential,fun x hx j n hn =>
    (l.initial x (hx.trans hr) j n hn).trans hc,fun x hx => l.exact x (hx.trans hr),
    hu,Wave.travel hp hu⟩

def gauge (Q : α × ℝ → Domain m → ℂ) (π : α → Params m) (A b : α → ℝ) (i : α) :=
  b i - (Q (i,A i) ((0:ℝ),π i)).re

namespace Solved
variable (q : Solved h u Q π)
include q

theorem local_model (b : α → ℝ) (k : ℕ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l,
      LocalModel (d i) (A i) (b i) (s.size (-K) i) (s.size K i) k
        (onRay u Q π (gauge Q π A b) i) := by
  let c := gauge Q π A b
  obtain ⟨j,hj⟩ := q.bounded c k
  obtain ⟨l,hl⟩ := q.solution.model.density_bound q.small c
  obtain ⟨r,hr,h'⟩ := Scale.closed (hj.and (hl.and (q.physical c)))
  let K := max r (max j l)
  refine ⟨K,hr.trans_le (le_max_left _ _),?_⟩
  filter_upwards [q.prescribed c,h',s.nonneg] with i he hi hs
  have hr' : s.size (-K) i ≤ s.size (-r) i := Scale.mono hs (neg_le_neg (le_max_left _ _))
  have hc : s.size j i ≤ s.size K i :=
    Scale.mono hs ((le_max_left j l).trans (le_max_right _ _))
  have hd : s.size l i ≤ s.size K i :=
    Scale.mono hs ((le_max_right j l).trans (le_max_right _ _))
  have hm x (hx : |x| ≤ s.size (-K) i) t ht := ((hi x (hx.trans hr')).2.1 t ht).trans hd
  exact ⟨he,add_sub_cancel _ _,fun x hx j n hn => ((hi x (hx.trans hr')).1 j n hn).trans hc,
    fun x hx => (hi x (hx.trans hr')).2.2,hm,Wave.travel (s.pos _ _).le hm⟩

end Solved

end
end Tidal.Realize
