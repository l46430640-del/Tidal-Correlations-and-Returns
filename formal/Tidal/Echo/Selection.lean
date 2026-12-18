import Tidal.Echo.Support
import Tidal.Science.Logbook

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal
open Crossover (Base size size_pos size_le log_size_pos same_Q First)
open Watch (time)

/-! On a positive compact set the complete length record
determines the logarithmic expansion. Its resolution is uniform
over every pair of expansions, including the exceptional ones. -/

def firstLength (u v : ℕ → ℕ) := sInf {n | u n ≠ v n}
def splitAt (x y : ℝ) := firstLength (digit x) (digit y)

structure Uniform (E : Set ℝ) (f : ℝ → ℝ) : Prop where
  regular : Watch.Regular (f '' E)
  comparison : ∃ K ≥ 0, ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ exp K*|f x-f y| ∧
    |f x-f y| ≤ exp K*|x-y|

variable {E S : Set ℝ} {f : ℝ → ℝ} {x y K : ℝ}

theorem shrink (h : Fiber E f K) (hf : Measurable f) (hp : 0 < volume E) :
    ∃ A ⊆ E, IsCompact A ∧ 0 < volume A ∧ Thick A ∧ Watch.Regular (f '' A) := by
  obtain ⟨U,hm,hr,hh⟩ := Watch.cover
  let V (i : ℕ) := E ∩ f ⁻¹' U i
  have he : ∃ i, 0 < volume (V i) := by
    by_contra! hb
    have ha : volume E ≤ volume (⋃ i, V i) := by
      apply measure_mono_ae
      apply (ae_restrict_iff' h.domain).mp
      filter_upwards [h.pull hh,ae_restrict_mem h.domain] with t ht ht'
      obtain ⟨i,hi⟩ := ht
      exact mem_iUnion.mpr ⟨i,ht',hi⟩
    rw [measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (hb i)] at ha
    exact hp.not_ge ha
  obtain ⟨i,hi⟩ := he
  obtain ⟨W,hW,hw,hp'⟩ := (h.domain.inter (hf (hm i))).exists_lt_isCompact hi
  obtain ⟨A,he,hc,hv,hd⟩ := support hw
  have hA := he.trans hW
  have hs : f '' A ⊆ U i := image_subset_iff.mpr (hA.trans inter_subset_right)
  refine ⟨A,hA.trans inter_subset_left,hc,hp'.trans_eq hv.symm,hd,fun _ hx => (hr i).point _ (hs hx),?_⟩
  intro δ hδ
  obtain ⟨B,hB,hb⟩ := (hr i).blocks _ hδ
  exact ⟨B,hB,hb.mono fun _ hn _ hx => hn _ (hs hx)⟩

theorem Uniform.distinct (h : Uniform E f) (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) :
    f x ≠ f y := by
  obtain ⟨K,_,ht⟩ := h.comparison
  intro he
  have hl := (ht x hx y hy).1
  simp [he,sub_eq_zero,hne] at hl

theorem firstLength_spec {u v : ℕ → ℕ} (h : u ≠ v) :
    First (fun i => u i ≠ v i) (firstLength u v) := by
  have hi : {n | u n ≠ v n}.Nonempty := Function.ne_iff.mp h
  exact ⟨Nat.sInf_mem hi,fun _ hi' he => hi'.not_ge (Nat.sInf_le he)⟩

theorem diverge (hx : Point x) (hy : Point y) (hne : x ≠ y) :
    Deviation.Agree (splitAt x y) x y ∧ digit x (splitAt x y) ≠ digit y (splitAt x y) := by
  have hu (i : ℕ) (he : digit x i = digit y i) : digits x i = digits y i := by
    apply PNat.eq
    rwa [hx.nat_digit,hy.nat_digit]
  have hf : digit x ≠ digit y := by
    intro he
    exact hne (hx.code.symm.trans ((congrArg gaussCode (funext fun i => hu i (congrFun he i))).trans
      hy.code))
  exact ⟨fun i hi => hu i (not_not.mp ((firstLength_spec hf).2 _ hi)),(firstLength_spec hf).1⟩

theorem of_section {u : Flux.Base} {C σ : ℝ}
    (h : Selection.Family C σ u) (hs : E ⊆ Selection.selected C σ u)
    (hr : Watch.Regular (Selection.record u '' E)) : Uniform E (Selection.record u) := by
  refine ⟨hr,?_⟩
  let L := max (4*(u 0)^6) (16*(4*(u 0)^3+1))
  refine ⟨L,(show 0 ≤ 4*(u 0)^6 by positivity).trans (le_max_left ..),fun x hx y hy => ?_⟩
  have hl : L ≤ exp L := by linarith only [add_one_le_exp L]
  obtain ⟨h1,h2⟩ := h.bilip (hs hx) (hs hy)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hl) (abs_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hl) (abs_nonneg _))⟩

theorem select {A : Set ℝ} {u : Flux.Base} {C σ : ℝ}
    (h : Selection.Family C σ u) (hs : A ⊆ Selection.selected C σ u) (hc : IsCompact A)
    (hp : 0 < volume A) :
    ∃ E ⊆ A, IsCompact E ∧ 0 < volume E ∧ Thick E ∧ Uniform E (Selection.record u) := by
  obtain ⟨E,hf,hk,ht,hd,hr⟩ := shrink (Watch.restrict h.fiber hs hc.measurableSet)
    (Selection.measurable_record u) hp
  exact ⟨E,hf,hk,ht,hd,of_section h (hf.trans hs) hr⟩

end
end Tidal.Echo
