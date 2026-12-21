import Tidal.Takeoff.Polar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Bounds Real
open scoped ContDiff ENat
variable {α : Type*} {s : Scale α} {z : α → Point} {ν : ℝ}
  {A d n g θ : α → ℝ} {K : Set Point} {m k : ℕ} {δ G : ℝ} {f : Point → ℝ}
open Realize
variable {V L J : Set ℝ} {σ : α → ℝ}

def lifted (L : Set ℝ) := L ∪ (fun x => x+π) '' L

theorem lifted_compact (h : IsCompact L) : IsCompact (lifted L) :=
  h.union (h.image (by fun_prop))

theorem lifted_safe (h : ∀ x ∈ L, sin x ≠ 0) : ∀ x ∈ lifted L, sin x ≠ 0 := by
  rintro x (hx|⟨y,hy,rfl⟩)
  · exact h _ hx
  · simpa using h y hy

theorem lift_angle (h : ∀ᶠ i in s.l, θ i ∈ L) (σ : α → ℝ) :
    ∀ᶠ i in s.l, angle (σ i) (θ i) ∈ lifted L := by
  filter_upwards [h] with i hi
  unfold angle
  split
  · exact Or.inl hi
  · exact Or.inr ⟨_,hi,rfl⟩

def zone (V L : Set ℝ) : Set Point := {0} ×ˢ V ×ˢ lifted L

theorem near_point (ha : Late s A) (hg : Near s g V) (hl : IsCompact L)
    (h : ∀ᶠ i in s.l, θ i ∈ L) (σ : α → ℝ) :
    Near s (fun i => point (A i) (g i) (σ i) (θ i)) (zone V L) := by
  have ht : Tendsto (fun i => exp (-A i/2)) s.l (𝓝 0) := by
    simp only [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ha.top.atTop_div_const two_pos))
  exact (Near.point ht).prod (hg.prod (Near.of_mem (lifted_compact hl) (lift_angle h σ)))

/-- Uniform scalar estimates on the returning leg. The compact set V
can consist of just one limiting speed. -/
structure Departure (s : Scale α) (A d n g σ : α → ℝ) (ν : ℝ)
    (V : Set ℝ) (m : ℕ) (δ G : ℝ) : Prop where
  positive : 0 < m
  even : Even m
  frequency : ν ≠ 0
  margin : 0 < δ
  small : δ < 1/4
  late : Late s A
  size : Bounds.Bounded s A
  twist : Bounds.Bounded s d
  density : Bounds.Bounded s n
  lower : Away s n
  leg : ∀ᶠ i in s.l, d i ≤ -δ*A i ∧ 0 < n i ∧ σ i ^ 2 = 1
  window : Near s g V
  speeds : ∀ v ∈ V, m+2+δ < v ∧ v < G

namespace Departure
variable (h : Departure s A d n g σ ν V m δ G)
include h

theorem slice (hl : IsCompact L) (hp : ∀ x ∈ L, sin x ≠ 0)
    (ht : ∀ᶠ i in s.l, θ i ∈ L) :
    Slice s A d n ν (fun i => point (A i) (g i) (σ i) (θ i)) (zone V L) m δ G := by
  refine ⟨⟨near_point h.late h.window hl ht σ,?_⟩,h.positive,h.even,h.frequency,h.margin,
    h.small,h.late,h.size,h.twist,h.density,h.lower,h.leg.mono fun _ hi => ⟨hi.1,hi.2.1⟩⟩
  rintro y ⟨hr,hg,ha⟩
  exact ⟨hr,lifted_safe hp _ ha,h.speeds _ hg⟩

theorem select (hl : IsCompact L) (hp : ∀ x ∈ L, sin x ≠ 0)
    (ht : ∀ᶠ i in s.l, θ i ∈ L) (ho : IsOpen J) (hj : ∀ v ∈ V, (v - m)/2 ∈ J)
    (b : α → ℝ) (k : ℕ) :
    ∃ R, 0 < R ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (encode m (circle ν (σ i*(A i/4)) (-σ i*n i*g i) (n i) (θ i)) (d i)) (A i) (b i)
        (s.size (-R) i) (s.size R i) δ (s.size (-1) i) k w q N B ∧
      RegularOn (A i) (s.size (-R) i) w ∧ ∀ x ∈ interval (s.size (-R) i), q x ∈ J := by
  obtain ⟨R,hR,he⟩ := (h.slice hl hp ht).select ho (fun _ hy => hj _ hy.2.1) b k
  refine ⟨R,hR,?_⟩
  filter_upwards [he,h.leg] with i hi hg
  rw [circle_eq hg.2.2 hg.2.1.ne']
  exact hi

end Departure

end
end Tidal.Takeoff
