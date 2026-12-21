import Tidal.Collar.Region

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

open Landing Real
variable {m : ℕ} {A s p d n g σ θ t : α → ℝ} {ν δ₀ G κ c R q : ℝ}
  {V L J : Set ℝ} {o : Turn.Orbit}

open LocalWave
variable {W : α → Wave}

def available (b : Window α) (o : Turn.Orbit) (κ ν c : ℝ) (m : ℕ) (q : ℝ) (J : Set ℝ)
    (t θ : α → ℝ) (R : ℝ) (W : α → Wave) :=
  ∀ᶠ i in b.s.l, Local o κ ν c m (margin q) J m (t i) (θ i)
    (b.s.size (-R) i) (b.s.size R i) (b.s.size (-1) i) (W i)

def pieces (o : Turn.Orbit) (κ : ℝ) (t : α → ℝ) (W : α → Wave) (i : α) :=
  trace (W i) (times o κ t i)

theorem narrow (b : Window α) (a : ℝ) : ∀ᶠ i in b.s.l, b.w i < b.s.size a i := by
  filter_upwards [b.tiny (a-1),b.s.enlarge a 2] with i hi he
  linarith [b.pos i]

namespace Region
variable (h : Region b o κ ν m q t σ θ L)
include h

variable (hw : available b o κ ν c m q J t θ R W)
include hw

omit h in
theorem good : On b (fun i x => ∀ᶠ y in 𝓝 x, (pieces o κ t W i).Valid y) := by
  unfold On
  filter_upwards [hw,narrow b (-R)] with i hi hv x hx
  obtain ⟨_,_,_,hr,hs,_⟩ := hi
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (hx.trans_lt hv))] with y hy
  exact trace_valid hs (le_of_lt hy) (hr.model.exact y (le_of_lt hy) _ le_rfl)

theorem jets :
    ∀ᶠ i in b.s.l, Piece.Full m (pieces o κ t W i) (radialData o ν c t θ i) :=
  (h.actual.and hw).mono fun _ hi => model_jets hi.1.1 h.dep.frequency hi.2 (b.s.pos _ _)

theorem local_data : Data b m (pieces o κ t W) := by
  have he : On b (fun i x => InitialBound (W i) (times o κ t i) (b.s.size R i) m x) := by
    unfold On
    filter_upwards [hw,b.tiny (-R)] with i hi hu x hx
    obtain ⟨_,_,_,hr,_⟩ := hi
    exact hr.model.initial x (hx.trans hu)
  have hg := good hw
  refine ⟨hg,fun j => ⟨_,power_bound _ R,?_⟩,⟨_,power_bound _ R,?_⟩,?_⟩
  · refine (hg.and he).mono fun _ hi x hx => ⟨(hi.1 x hx).self_of_nhds.smooth j,fun l hl => ?_⟩
    rw [one]; exact hi.2 x hx (some j) l hl
  · refine (hg.and he).mono fun _ hi x hx => ⟨(hi.1 x hx).self_of_nhds.twist,fun l hl => ?_⟩
    rw [one]; exact hi.2 x hx none l hl
  · refine (bounded_value (h.actual.mono fun _ hi => hi.1) θ ν c).congr ?_
    filter_upwards [hw] with i hi
    obtain ⟨_,_,_,hr,_⟩ := hi
    exact hr.model.potential.symm

theorem matching :
    Matching b m (times o κ t) (pieces o κ t W) (radialData o ν c t θ) :=
  ⟨⟨h.local_data hw,h.data c,h.positive c,h.apart c,h.jets hw⟩,h.dep.size,h.gap c⟩

theorem join (hn : ∀ᶠ i in b.s.l, exp (-times o κ t i) ≤ b.w i) (hδ : 0 < δ) :
    ∃ p, ∀ᶠ i in b.s.l, Patch (times o κ t i) (b.w i) δ (b.s.size p i) (m-1)
      (pieces o κ t W i) (radialData o ν c t θ i)
      (spliced b δ (pieces o κ t W) (radialData o ν c t θ) i) := by
  have hm := h.size
  have hu := h.matching hw
  obtain _|m := m
  · omega
  exact hu.patch hn hδ

end Region

end
end Tidal.Collar
