import Tidal.Section.Bridge
import Tidal.Section.Regular
import Tidal.Advance.Markers
import Tidal.Causal.Radius
import Tidal.Counting.Record
import Tidal.Sharp.Resolution

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! No initial segment is thrown away in the calibration. On
a complete sweep both cuts have a decision rule. On a partial
one a crossing may have preceded the initial slice. -/

open Tidal.Frame Tides Particle Pulse Spectral

structure Calibrated (a : Train) (δ ν : ℝ) : Prop where
  tests : ∀ i, Verified a i δ
  height : ∀ i, ∀ t ∈ arc a i, ∀ θ, δ ≤ |sin θ| → event (pose a.o t θ) →
    ∀ V : Velocity, V.unit →
    let q := 1/a.r i
    let ω := Spectral.ratio (Boost.rest (pose a.o t θ) (lapse a.o t θ) V)
    |ω-q|+|ω-Shadow.q a.r i|+|Sharp.position (origin a i) (pose a.o t θ)|+
      |discrepancy (pose a.o t θ) q| ≤ exp (-(ν*a.T i))
  early : ∀ i, ∀ t ∈ arc a i, ∀ θ, δ ≤ |sin θ| →
    passage (pose a.o t θ) → signals a i (pose a.o t θ)

variable {c C K δ ν η : ℝ} {a : Train} {u : Base} {θ : ℝ → ℝ}

theorem calibrate (K : ℝ) (hd : 0 < δ) (hl : 1 ≤ ν) (hu : ν < 2) :
    ∀ᶠ A in atTop, ∀ a : Train, A ≤ a.T 0 → Controlled a K → Calibrated a δ ν := by
  obtain ⟨B,hB⟩ := verified K hd
  obtain ⟨L,hL⟩ := Sharp.accuracy K hd hl hu
  obtain ⟨M,hM⟩ := markers K hd
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop L,eventually_ge_atTop M]
    with A hb hv hm b ht h
  refine ⟨hB _ h (hb.trans ht),?_,?_⟩
  · intro i t hti x he
    exact hL ⟨b,i,h,t,x,hti,he⟩ ((hv.trans ht).trans (b.time_mono.monotone (Nat.zero_le _)))
  · intro i t hti x he
    exact hM ⟨b,i,h,t,x,hti,he⟩ ((hm.trans ht).trans (b.time_mono.monotone (Nat.zero_le _)))

theorem Calibrated.sweeps (h : Calibrated a δ ν)
    (hs : ∀ t ≥ a.z 0, Flying a.o θ δ t) : complete a θ δ ∧
    (∀ j, j ≠ 0 → (∃! t, Pass a j θ t) ∧ ((∃! t, Ended a j θ t) ↔ 1/2 < a.r j)) ∧
    (∀ j t, Ended a j θ t →
      1/2 < a.r j ∧ (one (body a θ t) ↔ cutLevel < a.r j)) ∧
    (a.r 0 ≤ 1/2 → (∀ t, ¬Ended a 0 θ t) ∧
      ∀ t, Pass a 0 θ t → -4 ≤ (S (body a θ t)).re) := by
  have hc : complete a θ δ := fun j => ⟨h.tests j,fun _ ht => hs _
    (((zeroes a).monotone (Nat.zero_le _)).trans (arc_slot ht).1)⟩
  have he (j : ℕ) (t : ℝ) (hp : Ended a j θ t) :
      1/2 < a.r j ∧ (one (body a θ t) ↔ cutLevel < a.r j) := by
    obtain ⟨_,_,_,_,hg,_,hu⟩ := (hc j).at_end hp.1 hp.2
    exact ⟨hg,hu⟩
  refine ⟨hc,fun j hj => ⟨(hc j).passage_once hj,(hc j).end_once hj⟩,he,fun hr =>
    ⟨fun t ht => hr.not_gt (he _ t ht).1,fun t ht => ?_⟩⟩
  exact le_of_not_gt fun hx => hr.not_gt
    ((h.early 0 _ ht.1 _ ((hc 0).speed t ht.1).1 ht.2).1.mp hx)

theorem readout (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hl : 1 ≤ ν) (hu : ν < 2)
    (he : 0 < η) :
    ∀ᶠ A in atTop, ∀ u : Base, A ≤ u 0 → Regular c C ν u ∧
      ∀ l ∈ E c C u, ∀ a, Selection.Launch a (Selection.datum u l) →
        Causal.horizon a.o (u 0) < η ∧ Calibrated a δ ν := by
  obtain ⟨K,hK⟩ := majorant hc hC
  obtain ⟨B,hB⟩ := eventually_atTop.1 (Data.reach_small he)
  filter_upwards [Section.transverse hc hC hl hu,hK.prepare,calibrate K hd hl hu,
    eventually_ge_atTop B] with A hr hp hm hb v ht
  refine ⟨hr v ht,fun l he a ha => ?_⟩
  have hz : a.T 0 = v 0 := ha.T_eq
  have hw := hp _ ht l he a ha
  have hv : a.o.T a.o.a ≤ v 0 := by rw [← hz,Train.T,ha.zero,ha.start]
  exact ⟨(Causal.horizon_bound hw.tail hv).trans_lt (hB _ (hb.trans ht)),hm a (ht.trans hz.ge) hw⟩

end
end Tidal.Section
