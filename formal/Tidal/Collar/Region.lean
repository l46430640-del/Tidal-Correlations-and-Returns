import Tidal.Collar.Spread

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

def radialData (o : Turn.Orbit) (ν c : ℝ) (t θ : α → ℝ) (i : α) :=
  base o ν c (t i) (θ i)

def times (o : Turn.Orbit) (κ : ℝ) (t : α → ℝ) (i : α) := Landing.clock o κ (t i)

structure Region (b : Window α) (o : Turn.Orbit) (κ ν : ℝ) (m : ℕ) (q : ℝ)
    (t σ θ : α → ℝ) (L : Set ℝ) : Prop where
  size : 4 ≤ m
  dep : Departure b.s (times o κ t) (twist o ∘ t) (o.n ∘ t) (rate o ∘ t) σ ν
    {endSpeed m q} m (margin q) (endSpeed m q+1)
  actual : ∀ᶠ i in b.s.l, o.a ≤ t i ∧ o.s (t i) = σ i * (times o κ t i / 4) ∧
    o.p (t i) = -σ i*o.n (t i)*rate o (t i)
  arc : IsCompact L
  away : ∀ x ∈ L, sin x ≠ 0
  center : ∀ᶠ i in b.s.l, θ i ∈ L

theorem bounded_value {s : Scale α} (ht : ∀ᶠ i in s.l, o.a ≤ t i) (θ : α → ℝ) (ν c : ℝ) :
    Bounds.Bounded s (fun i => potential o ν c (t i) (θ i)) := by
  have hh : Bounds.Bounded s (fun i => o.h (t i)) := by
    refine (Bounds.Bounded.const s (o.h o.a)).mono (ht.mono fun i hi => ?_)
    simpa [Real.norm_eq_abs,abs_of_pos (o.hpos hi),abs_of_pos (o.hpos le_rfl)]
      using o.h_le le_rfl hi
  have hp : Bounds.Bounded s (fun i => o.p (t i)) := by
    refine hh.mono (ht.mono fun _ hi => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (o.hpos hi)]; exact (o.p_lt hi).le
  have hc : Bounds.Bounded s (fun i => cos (θ i)) :=
    (Bounds.Bounded.const s (1:ℝ)).mono (.of_forall fun i => by
      rw [norm_one,Real.norm_eq_abs]; exact abs_cos_le_one _)
  simp only [potential,div_eq_mul_inv]
  exact (Bounds.Bounded.const s c).add ((((Bounds.Bounded.const s (2:ℝ)).mul hh).sub
    (hp.mul hc)).mul (Bounds.Bounded.const s ν⁻¹))

namespace Region
variable (h : Region b o κ ν m q t σ θ L)
include h

theorem slice :
    Slice (span b) (times o κ t ∘ Prod.fst) ((twist o ∘ t) ∘ Prod.fst)
      ((o.n ∘ t) ∘ Prod.fst) ν (shifted (times o κ t) (rate o ∘ t) σ θ ν)
      (zone {endSpeed m q} L) m (margin q) (endSpeed m q+1) :=
  full_slice h.dep h.arc h.away h.center

theorem shifted_jet (c : ℝ) (j : Field) (l : ℕ) :
    ∀ᶠ u in (span b).l, iteratedDeriv l ((radialData o ν c t θ u.1).p j) u.2 =
      iteratedDeriv l (radial ν (times o κ t u.1) (o.n (t u.1))
        (shifted (times o κ t) (rate o ∘ t) σ θ ν u) j) 0 := by
  filter_upwards [(spread b).tends.eventually h.actual,(spread b).tends.eventually h.dep.leg]
    with u hu hv
  simp only [radialData,base,original,shifted,Function.comp_apply,hu.2.1,hu.2.2]
  rw [center_shift,circle_eq hv.2.2 (o.npos hu.1).ne']

theorem data (c : ℝ) : Data b m (radialData o ν c t θ) := by
  have hg : ∀ᶠ i in b.s.l, ∀ x, (radialData o ν c t θ i).Valid x :=
    h.actual.mono fun _ hi x => base_valid hi.1 h.dep.frequency _ _ x
  refine ⟨hg.mono fun _ hi _ _ => .of_forall hi,fun j => ?_,Ordinary.const h.dep.twist,?_⟩
  · apply ordinary_of_bounds (hg.mono fun _ hi x _ => (hi x).smooth j)
    intro l _
    exact (h.slice.jets h.slice.size h.slice.density ν j l).congr ((h.shifted_jet c j l).mono fun _ hu => hu.symm)
  · simpa [radialData,base] using bounded_value (h.actual.mono fun _ hi => hi.1) θ ν c

theorem positive (c : ℝ) : Positive b (fun i => (radialData o ν c t θ i).p .n) := by
  obtain ⟨p,hp⟩ := h.dep.lower
  exact ⟨p,(hp.and h.actual).mono fun _ hi _ _ => by
    simpa only [radialData,base,original,circle,Real.norm_eq_abs,Function.comp_apply,abs_of_pos (o.npos hi.2.1)]
      using hi.1⟩

theorem apart (c : ℝ) : Apart b (fun i => (radialData o ν c t θ i).p .F) := by
  obtain ⟨p,hp⟩ := h.slice.ready.slopes 0 h.dep.positive
  refine ⟨p,?_⟩
  have he := h.shifted_jet c .F 0
  simp only [iteratedDeriv_zero] at he
  have hh : ∀ᶠ u in (span b).l, (span b).size p u ≤
      |(radialData o ν c t θ u.1).p .F u.2| := by
    filter_upwards [hp,he] with u hu hv
    rw [hv,← Real.norm_eq_abs]; exact hu
  exact hh

theorem gap (c : ℝ) :
    On b (fun i x => -times o κ t i ≤ (radialData o ν c t θ i).p .f x ∧
      (radialData o ν c t θ i).p .f x ≤ 0) := by
  have he := h.shifted_jet c .f 0
  simp only [iteratedDeriv_zero] at he
  have hs := h.slice.ready
  have hh : ∀ᶠ u in (span b).l, -times o κ t u.1 ≤ (radialData o ν c t θ u.1).p .f u.2 ∧
      (radialData o ν c t θ u.1).p .f u.2 ≤ 0 := by
    filter_upwards [hs.gap,he,hs.late.top.eventually (eventually_ge_atTop 0)] with u hu hv ha
    rw [hv]
    simp only [Takeoff.center,Function.comp_apply] at hu ha
    have hp := mul_nonneg hs.margin.le ha
    constructor <;> linarith only [hp,hu.2.2.1,hu.2.2.2.1]
  exact hh

end Region

end
end Tidal.Collar
