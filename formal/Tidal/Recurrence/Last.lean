import Tidal.Recurrence.Strip

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! Charge a visit to the last visit on the finite list. The decision that
j is last depends only on the two tails at j, so the overlap estimate can
be applied without conditioning on any part of the past. -/

variable {r : ℕ → ℝ} {i j : ℕ} {F : Finset ℕ}

def visits (r : ℕ → ℝ) (i : ℕ) := moves i i ⁻¹' zone (r i)

def after (r : ℕ → ℝ) (F : Finset ℕ) (j : ℕ) :=
  zone (r j) \ ⋃ k ∈ F, ⋃ (_ : j < k), moves (k-j) (k-j) ⁻¹' zone (r k)

def last (r : ℕ → ℝ) (F : Finset ℕ) (j : ℕ) := moves j j ⁻¹' after r F j

theorem visits_meas (r : ℕ → ℝ) (i : ℕ) : MeasurableSet (visits r i) :=
  measurable_moves i i (zone_meas _)

theorem after_meas (r : ℕ → ℝ) (F : Finset ℕ) (j : ℕ) : MeasurableSet (after r F j) := by
  apply (zone_meas _).diff
  exact MeasurableSet.iUnion fun k => .iUnion fun _ => .iUnion fun _ =>
    measurable_moves _ _ (zone_meas _)

theorem last_meas (r : ℕ → ℝ) (F : Finset ℕ) (j : ℕ) : MeasurableSet (last r F j) :=
  measurable_moves _ _ (after_meas ..)

theorem mem_last {p : Pair} :
    p ∈ last r F j ↔ p ∈ visits r j ∧ ∀ k ∈ F, j < k → p ∉ visits r k := by
  simp only [last,after,visits,mem_preimage,Set.mem_sdiff,mem_iUnion,not_exists,moves_add]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,fun k hk hj => ?_⟩
    simpa only [Nat.sub_add_cancel hj.le] using h' k hk hj
  rintro ⟨h,h'⟩
  refine ⟨h,fun k hk hj => ?_⟩
  simpa only [Nat.sub_add_cancel hj.le] using h' k hk hj
theorem disjoint (r : ℕ → ℝ) (F : Finset ℕ) : (F : Set ℕ).PairwiseDisjoint (last r F) := by
  intro j hj k hk h
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨hp,hp'⟩ := mem_last.mp hp
  obtain ⟨hq,hq'⟩ := mem_last.mp hq
  rcases h.lt_or_gt with h|h
  · exact hp' k hk h hq
  exact hq' j hj h hp

theorem cover (hi : i ∈ F) :
    visits r i ⊆ ⋃ j ∈ F, visits r i ∩ last r F j := by
  intro p hp
  let s := F.filter (fun j => p ∈ visits r j)
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hp⟩⟩
  obtain ⟨hj,hq⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hj,hp,mem_last.mpr ⟨hq,fun k hk h hu =>
    (not_le.mpr h) (s.le_max' _ (Finset.mem_filter.mpr ⟨hk,hu⟩))⟩⟩⟩

def weight (r : ℕ → ℝ) (i j : ℕ) := if i ≤ j then r i+blur (j-i) else 0

theorem charge (hr : 0 ≤ r i) (hi : i ∈ F) (j : ℕ) :
    invariant.real (visits r i ∩ last r F j) ≤
      128*weight r i j*invariant.real (last r F j) := by
  unfold weight
  split
  next hj =>
    have he : visits r i ∩ last r F j ⊆
        moves i i ⁻¹' (band (r i) ∩ moves (j-i) (j-i) ⁻¹' after r F j) := by
      intro p hp
      refine ⟨hp.1.2,?_⟩
      rw [mem_preimage,moves_add,Nat.sub_add_cancel hj]
      exact hp.2
    apply (measureReal_mono he).trans
    rw [(preserve _).measureReal_preimage ((measured _).inter
      (measurable_moves _ _ (after_meas ..))).nullMeasurableSet,
      last,(preserve _).measureReal_preimage (after_meas ..).nullMeasurableSet]
    exact overlap hr _ (after_meas ..)
  next hj =>
    have he : visits r i ∩ last r F j = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h =>
        (mem_last.mp h.2).2 i hi (lt_of_not_ge hj) h.1
    simp [he]

end
end Tidal.Recurrence
