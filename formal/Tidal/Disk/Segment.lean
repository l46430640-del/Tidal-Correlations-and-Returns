import Tidal.Disk.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

/-- A closed time interval with a finite initial time. The projection is used
only to take ordinary derivatives of primitives up to the endpoints. -/
structure Segment (S : Set ℝ) where
  a : ℝ
  first : IsLeast S a
  connected : OrdConnected S
  closed : IsClosed S
  project : ℝ → ℝ
  cont : Continuous project
  mem : ∀ t, project t ∈ S
  fix : ∀ t ∈ S, project t = t

namespace Segment

def ray (a : ℝ) : Segment (Ici a) where
  a := a
  first := isLeast_Ici
  connected := ordConnected_Ici
  closed := isClosed_Ici
  project := fun t => max a t
  cont := continuous_const.max continuous_id
  mem := fun t => le_max_left a t
  fix := fun _ ht => max_eq_right ht

def finite {a b : ℝ} (h : a ≤ b) : Segment (Icc a b) where
  a := a
  first := isLeast_Icc h
  connected := ordConnected_Icc
  closed := isClosed_Icc
  project := fun t => max a (min t b)
  cont := continuous_const.max (continuous_id.min continuous_const)
  mem := fun _ => ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩
  fix := fun _ ht => by rw [min_eq_left ht.2, max_eq_right ht.1]

variable {S : Set ℝ} (I : Segment S) {s t : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem deriv {f : ℝ → E} (hf : ContinuousOn f S) (ht : t ∈ S) :
    HasDerivWithinAt (fun b => ∫ s in I.a..b, f s) (f t) S t := by
  have hc : Continuous (fun s => f (I.project s)) :=
    hf.comp_continuous I.cont I.mem
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable I.a t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  rw [I.fix t ht] at hd
  apply hd.hasDerivWithinAt.congr _ _
  · intro b hb
    exact intervalIntegral.integral_congr fun s hs =>
      congrArg f (I.fix s (I.connected.uIcc_subset I.first.1 hb hs)).symm
  · exact intervalIntegral.integral_congr fun s hs =>
      congrArg f (I.fix s (I.connected.uIcc_subset I.first.1 ht hs)).symm

omit [CompleteSpace E] in
theorem tail_eq {f : ℝ → E} (hi : IntegrableOn f (S ∩ Ioi I.a)) (ht : t ∈ S) :
    (∫ s in S ∩ Ioi t, f s) = (∫ s in S ∩ Ioi I.a, f s) - ∫ s in I.a..t, f s := by
  have ha := I.first.2 ht
  have hm (b : ℝ) : (volume.restrict S).restrict (Ioi b) =
      volume.restrict (S ∩ Ioi b) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm]
  have hi' : IntegrableOn f (Ioi I.a) (volume.restrict S) := by
    rwa [IntegrableOn,hm]
  have he := intervalIntegral.integral_Ioi_sub_Ioi hi' ha
  have hs : Ioc I.a t ⊆ S := Ioc_subset_Icc_self.trans (I.connected.out I.first.1 ht)
  rw [hm, hm, intervalIntegral.integral_of_le ha, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hs, ← intervalIntegral.integral_of_le ha] at he
  rw [← he, sub_sub_cancel]

theorem tail_deriv {f : ℝ → E} (hf : ContinuousOn f S)
    (hi : IntegrableOn f (S ∩ Ioi I.a)) (ht : t ∈ S) :
    HasDerivWithinAt (fun b => ∫ s in S ∩ Ioi b, f s) (-f t) S t := by
  exact ((I.deriv hf ht).const_sub _).congr (fun _ hb => I.tail_eq hi hb) (I.tail_eq hi ht)

end Segment

end
end Tidal.Disk
