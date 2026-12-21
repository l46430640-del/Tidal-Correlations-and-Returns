import Tidal.Realize.Theorem
import Tidal.Smooth.Connection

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
open Endpoint
open Smooth

def RegularOn (a r : ℝ) (w : Wave) :=
  ∃ R, r < R ∧ Smooth.Regular a (Ioo (-R) R) w ∧ Smooth.Lift a (Ioo (-R) R) w

theorem Result.reduce {v : Vector m} {a b r C j r' C' : ℝ} {w : Wave}
    {q N : ℝ → ℝ} {B : ℝ} (h : Result v a b r C δ j k w q N B)
    (hr : r' ≤ r) (hc : C ≤ C') (hp : 0 ≤ C') :
    Result v a b r' C' δ j k w q N B := by
  have hs : interval r' ⊆ interval r := Icc_subset_Icc (neg_le_neg hr) hr
  have l : Settles w (interval r') q N B :=
    ⟨isCompact_Icc,fun _ hx => h.limit.ordered _ (hs hx),fun _ hx => h.limit.pos _ (hs hx),
      fun _ hx => h.limit.parameter _ (hs hx),fun _ hx => h.limit.density _ (hs hx),
      fun _ hx => h.limit.limit _ (hs hx)⟩
  exact ⟨h.model.shrink hr hc hp,l,l.nonflat,fun _ hx => h.gap _ (hs hx),
    fun _ hx => h.accuracy _ (hs hx)⟩

namespace Solved
variable (q : Solved h u Q π)
include q

theorem regular_on (c : α → ℝ) :
    ∃ l, ∀ᶠ i in s.l, RegularOn (A i) (s.size l i) (onRay u Q π c i) := by
  obtain ⟨l,hl⟩ := Smooth.uniform q.solution.model
  refine ⟨l-1,?_⟩
  filter_upwards [hl,q.real,(q.small.over h.late).tends.eventually (s.small _ l),
    s.enlarge l 2] with i hi hr hp ht
  let J := Ioo (-s.size l i) (s.size l i)
  have he x (hx : x ∈ J) : ((x:ℂ),π i) ∈ ball (0:Domain m) (s.size l i) := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Complex.norm_real,Real.norm_eq_abs]
    exact ⟨abs_lt.mpr hx,hp⟩
  refine ⟨s.size l i,by linarith [s.pos (l-1) i],hi.1.regular isOpen_Ioo he c,
    hi.1.connection isOpen_Ioo he (c i) ?_⟩
  intro t ht x hx
  obtain ⟨hu,hq⟩ := hi.2 _ (he _ hx) ⟨rfl,hr⟩ t ht
  refine ⟨hu,?_⟩
  simp only [onRay,modelQ,Complex.ofReal_add]
  exact congrArg (· + (c i:ℂ)) (Complex.ext rfl hq.symm)

end Solved

/-- The spatial interval also carries a jointly smooth solution up to
the initial slice and both connection potentials for any positive twist
constant and arbitrary smooth initial connection. -/
theorem smooth_prescription (h : Input s A d δ G) (b : α → ℝ) (k : ℕ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (d i) (A i) (b i) (s.size (-K) i) (s.size K i) δ (s.size j i) k w q N B ∧
      RegularOn (A i) (s.size (-K) i) w := by
  obtain ⟨u,Q,π,H⟩ := h.solve
  obtain ⟨r,hr,h'⟩ := H.result b k j
  obtain ⟨l,hl⟩ := H.regular_on (gauge Q π A b)
  let K := max r (-l)
  refine ⟨K,hr.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h',hl,s.nonneg] with i hi he hs
  have h₁ : s.size (-K) i ≤ s.size (-r) i := Scale.mono hs (neg_le_neg (le_max_left _ _))
  have h₂ : s.size (-K) i ≤ s.size l i := Scale.mono hs (neg_le.mpr (le_max_right _ _))
  obtain ⟨R,hR,hreg⟩ := he
  exact ⟨_,_,_,_,hi.reduce h₁ (Scale.mono hs (le_max_left _ _)) (s.pos _ _).le,
    R,h₂.trans_lt hR,hreg⟩

end
end Tidal.Realize
