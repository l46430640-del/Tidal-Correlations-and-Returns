import Tidal.Takeoff.Encode
import Tidal.Realize.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Bounds Realize
open scoped ContDiff
variable {α : Type*} {s : Scale α} {A d : α → ℝ} {δ G : ℝ}
  {m k : ℕ} {p : α → Profile}

/-- Finite tests on the unaltered real profiles, in the coordinate
centered at the intended replacement. -/
structure Ready (s : Scale α) (A : α → ℝ) (p : α → Profile) (d : α → ℝ)
    (m : ℕ) (δ G : ℝ) : Prop where
  positive : 0 < m
  even : Even m
  late : Late s A
  size : Bounds.Bounded s A
  twist : Bounds.Bounded s d
  smooth : ∀ᶠ i in s.l, ∀ j, ContDiffAt ℝ ∞ (p i j) 0
  jets : ∀ j, ∀ k < m, Bounds.Bounded s (fun i => iteratedDeriv k (p i j) 0)
  margin : 0 < δ
  gap : ∀ᶠ i in s.l, m + 2 + δ ≤ p i .w 0 ∧ p i .w 0 ≤ G ∧
    δ*A i ≤ -p i .f 0 ∧ δ*A i ≤ A i + p i .f 0 ∧ d i ≤ -δ*A i ∧ 0 < p i .n 0
  density : Away s (fun i => p i .n 0)
  slopes : ∀ k < m, Away s (fun i => slope (p i) (k+1) 0)

namespace Ready
variable (h : Ready s A p d m δ G)
include h

theorem active : ∀ᶠ i in s.l, Active m (p i) := by
  have he : ∀ᶠ i in s.l, ∀ k < m, slope (p i) (k+1) 0 ≠ 0 :=
    (eventually_all_finite (finite_Iio m)).mpr fun k hk => (h.slopes k hk).ne
  exact (h.smooth.and he).mono fun _ hi => ⟨hi.1,hi.2⟩

theorem input : Input s A (fun i => encode m (p i) (d i)) δ G := by
  refine ⟨h.positive,h.even,h.late,h.size,Bounds.Bounded.vector ?_,h.margin,?_,?_,?_⟩
  · rintro (_|⟨j,k⟩)
    · exact h.twist
    · exact h.jets _ _ k.isLt
  · filter_upwards [h.gap] with i hi
    simp only [encoded_zero _ _ _ h.positive]
    exact hi
  · simpa only [encoded_zero _ _ _ h.positive] using h.density
  · intro k hk
    obtain ⟨b,hb⟩ := h.slopes k hk
    refine ⟨b,?_⟩
    filter_upwards [hb,h.active] with i hi ha
    rw [ha.forward_value _ hk,Complex.norm_real]
    exact hi

theorem apply (b : α → ℝ) (k : ℕ) (j : ℝ) :
    ∃ K, 0 < K ∧ ∀ᶠ i in s.l, ∃ w q N B,
      Result (encode m (p i) (d i)) (A i) (b i) (s.size (-K) i) (s.size K i)
        δ (s.size j i) k w q N B ∧ RegularOn (A i) (s.size (-K) i) w :=
  smooth_prescription h.input b k j

end Ready

end
end Tidal.Takeoff
