import Tidal.Counting.Surfaces

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! An exhaustive enumeration, including the possible partial pulse
at launch. The record starts with the first observed era marker. -/

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ → ℕ} {t u x δ C : ℝ} {i k : ℕ}

def complete (a : Train) (θ : ℝ → ℝ) (δ : ℝ) := ∀ i, Through a i θ δ

theorem Through.interior (h : Through a i θ δ) (ht : t ∈ arc a i)
    (he : event (body a θ t)) : t < crest a i := by
  apply ht.2.lt_of_ne
  rintro rfl
  have hh := h.endpoints.2.2
  rcases he with he|he
  · obtain ⟨_,_,_,_,_,hu⟩ := h.at_pass ht he
    exact hu.not_ge hh.1.le
  obtain ⟨_,_,_,_,hr,⟨_,hu⟩,_⟩ := h.at_end ht he
  exact hu.not_ge (hh.2 hr).2.le

theorem sorted (h : complete a θ δ) (hik : i < k)
    (ht : t ∈ arc a i) (hu : u ∈ arc a k) (he : event (body a θ t)) : t < u :=
  ((h i).interior ht he).trans_le (arc_order hik (right_mem_Icc.mpr
    ((contains a i).1.trans (contains a i).2)) hu)

theorem marked (hc : Timing.Chain a x j C) (hr : 1/2 < a.r i) : ∃ k, i = j k := by
  have hb : ∃ k, i ≤ j k := ⟨i,hc.increasing.id_le i⟩
  let k := Nat.find hb
  have hu : i ≤ j k := Nat.find_spec hb
  refine ⟨k,hu.eq_or_lt.elim id fun h => ?_⟩
  cases he : k with
  | zero => exact (hr.not_ge (hc.before _ (he ▸ h))).elim
  | succ k' =>
    have hl : j k' < i := not_le.mp (Nat.find_min hb (by change k' < k; omega))
    rw [he] at h
    exact (hr.not_ge (hc.inside k' _ hl h)).elim

theorem first_two (hc : Timing.Chain a x j C) (k : ℕ) : 2 ≤ j k :=
  hc.initial ▸ hc.increasing.monotone (Nat.zero_le k)

structure Record (a : Train) (j : ℕ → ℕ) (θ : ℝ → ℝ) (w : Duration.Schedule a j) : Prop where
  hitArc : ∀ i, w.hit i ∈ arc a i
  hit : ∀ i, w.initial ≤ i → Pass a i θ (w.hit i)
  hits : ∀ i t, Pass a i θ t → w.initial ≤ i ∧ t = w.hit i
  bit : ∀ k, Ended a (j k) θ (w.bit k)
  ends : ∀ i t, Ended a i θ t → ∃ k, i = j k ∧ t = w.bit k

theorem record (hc : Timing.Chain a x j C) (h : complete a θ δ) :
    ∃ w : Duration.Schedule a j, Record a j θ w := by
  let first := if ∃ t, Pass a 0 θ t then 0 else 1
  have first_le : first ≤ 1 := by unfold first; split <;> omega
  have hits (i : ℕ) : ∃ t ∈ arc a i, (first ≤ i → Pass a i θ t) ∧
      ∀ u, Pass a i θ u → first ≤ i ∧ u = t := by
    by_cases he : ∃ u, Pass a i θ u
    · obtain ⟨t,ht⟩ := he
      refine ⟨t,ht.1,fun _ => ht,fun u hu => ⟨?_,(h i).single hu ht⟩⟩
      by_cases hi : i = 0
      · subst i; exact le_of_eq (if_pos ⟨t,ht⟩)
      omega
    have hz : i = 0 := by_contradiction fun hi => he ((h i).passage_once hi).exists
    subst i
    exact ⟨a.z 0,contains a 0,by simp [first,he],fun u hu => (he ⟨u,hu⟩).elim⟩
  choose hit hloc hone hall using hits
  have ends (k : ℕ) : ∃ t, Ended a (j k) θ t :=
    (((h (j k)).end_once (by have := first_two hc k; omega)).mpr (hc.right k)).exists
  choose bit hb using ends
  let w : Duration.Schedule a j := {
    bit := bit, hit := hit, initial := first, partialHit := first_le
    begin := fun _ => active (hloc _)
    interlace := fun k =>
      ⟨((h _).earlier (hone _ (by have := first_two hc k; omega)) (hb k)).le,
        arc_order (Nat.lt_succ_self _) (hb k).1 (hloc _)⟩
    ordered := monotone_nat_of_le_succ fun i => arc_order (Nat.lt_succ_self i) (hloc _) (hloc _)
    sorted := monotone_nat_of_le_succ fun k =>
      arc_order (hc.increasing (Nat.lt_succ_self k)) (hb k).1 (hb _).1
    localize := fun k => arc_slot (hb k).1 }
  refine ⟨w,hloc,hone,hall,hb,fun i t ht => ?_⟩
  obtain ⟨_,_,_,_,hr,_⟩ := (h i).at_end ht.1 ht.2
  obtain ⟨k,rfl⟩ := marked hc hr
  exact ⟨k,rfl,(h _).single_end ht (hb k)⟩

end
end Tidal.Pulse
