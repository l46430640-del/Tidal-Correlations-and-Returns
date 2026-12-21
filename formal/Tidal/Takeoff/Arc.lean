import Tidal.Takeoff.Near

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Bounds Real
open scoped ContDiff ENat
variable {α : Type*} {s : Scale α} {z : α → Point} {ν : ℝ}
  {A d n g θ : α → ℝ} {K : Set Point} {m k : ℕ} {δ G : ℝ} {f : Point → ℝ}

theorem Near.jets (h : Near s z K) (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y)
    (ν : ℝ) (k : ℕ) :
    Bounds.Bounded s (fun i => iteratedDeriv k (row ν (z i) f) 0) := by
  simp only [iter_row,row,shift_zero]
  exact h.bounded fun y hy => (iter_smooth (hf y hy) ν k).continuousAt

theorem away_weight (hn : Away s n) (k : ℕ) :
    Away s (fun i => weight (n i) k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact Away.const s one_ne_zero
  | one => exact hn
  | more _ h _ => exact h

/-- A compact set of limiting speeds and angles, strictly inside the
requested speed range and disjoint from both poles. -/
structure Arc (s : Scale α) (z : α → Point) (K : Set Point) (m : ℕ) (δ G : ℝ) : Prop
    extends Near s z K where
  position : ∀ y ∈ K, y.1 = 0 ∧ sin y.2.2 ≠ 0 ∧ m+2+δ < y.2.1 ∧ y.2.1 < G

namespace Arc
variable (h : Arc s z K m δ G)
include h

theorem regular : ∀ y ∈ K, cap y + back y ≠ 0 := by
  rintro ⟨r,g,θ⟩ hy
  obtain ⟨hr,ht,_⟩ := h.position _ hy
  change r = 0 at hr
  subst r; exact at_face ht g

theorem smooth (ν : ℝ) : ∀ᶠ i in s.l, ∀ j,
    ContDiffAt ℝ ∞ (radial ν (A i) (n i) (z i) j) 0 := by
  have hc : Continuous (fun y => cap y + back y) := by unfold cap back; fun_prop
  have he := h.event (P := fun y => cap y + back y ≠ 0) fun y hy =>
    hc.continuousAt.eventually_ne (h.regular y hy)
  exact he.mono fun _ hi _ => radial_smooth hi _ _ _ _

theorem jets (ha : Bounds.Bounded s A) (hn : Bounds.Bounded s n)
    (ν : ℝ) (j : Realize.Field) (k : ℕ) :
    Bounds.Bounded s (fun i => iteratedDeriv k (radial ν (A i) (n i) (z i) j) 0) := by
  have hh := fun y hy => fields_smooth (h.regular y hy) ν
  cases j with
  | f =>
    have hf := h.toNear.jets (f := height) (fun y hy => (hh y hy).1) ν k
    rcases k with _|k
    · simp only [radial,iteratedDeriv_zero] at hf ⊢
      simpa only [div_eq_mul_inv] using (ha.neg.mul (Bounds.Bounded.const s (4:ℝ)⁻¹)).add hf
    · simpa only [radial,iteratedDeriv_const_add (Nat.succ_pos k)] using hf
  | n =>
    simp only [radial,iteratedDeriv_const]
    split
    · exact hn
    · exact Bounds.Bounded.const s _
  | w => exact h.toNear.jets (fun y hy => (hh y hy).2.1) ν k
  | M => exact h.toNear.jets (fun y hy => (hh y hy).2.2.1) ν k
  | F =>
    simp only [radial,iteratedDeriv_const_mul_field]
    exact hn.mul (h.toNear.jets (fun y hy => (hh y hy).2.2.2) ν k)

theorem slopes (ha : 0 < δ) (hv : ν ≠ 0) (hn : Away s n) (A : α → ℝ)
    (hk : k < m) :
    Away s (fun i => slope (radial ν (A i) (n i) (z i)) (k+1) 0) := by
  have he : ∀ y ∈ K, ∀ j ≤ m, family ν j y ≠ 0 := by
    rintro ⟨r,g,θ⟩ hy j hj
    obtain ⟨hr,ht,hg,_⟩ := h.position _ hy
    change r = 0 at hr
    change (m:ℝ)+2+δ < g at hg
    subst r
    exact face_ne hv ht (by linarith [show (j:ℝ) ≤ m by exact_mod_cast hj])
  have hs : Away s (fun i => family ν (k+1) (z i)) := h.away (fun y hy =>
    (family_smooth (h.regular y hy) fun j hj => he y hy (j+1) (by omega)).continuousAt)
    (fun y hy => he y hy (k+1) hk)
  refine ((away_weight hn (k+1)).mul hs).congr ?_
  filter_upwards [hn.ne] with i hi
  simp only [normalized hi,row,shift_zero]

end Arc

end
end Tidal.Takeoff
