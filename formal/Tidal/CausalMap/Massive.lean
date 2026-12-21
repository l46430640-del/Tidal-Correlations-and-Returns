import Tidal.CausalMap.Maps

open Set Filter Topology Metric MeasureTheory
namespace Tidal.CausalMap
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica
open Pilot (Plane jump Deck)
open Liouville Transport
open Scattering (Space FinalGauge exists_gauge)
open Volterra (Exact Through Trajectory)
open Optical (Travel)
open Photon (alive)
open scoped Classical ContDiff
variable {s : Model} {r : Reference} {a b l t T : ℝ} {u : unitInterval}
  {g : FinalGauge r.o r.offset} {μ q : Plane} {z w : Space}

variable (h : Radial s r) (hw : Travel r.o l)
include h

theorem massive (ha : a ≠ 0) (ht : 0 ≤ t) (hu : Photon.dial r.o l t = u) (z : Space) :
    forward s r hw u a (Photon.scale |a| z) =
      Photon.scale |a| (flow s (r.clock t) z) := by
  unfold forward conjugate
  rw [Function.comp_apply,Function.comp_apply,encode_scale,
    Photon.positive_time hw ha _ ht hu,← h.conjugate ht,decode_scale,decode_encode]

theorem massive_end (ha : a ≠ 0) (z : Space) :
    forward s r hw 1 a (Photon.scale |a| z) = Photon.scale |a| (finish s z) := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  unfold forward conjugate
  rw [Function.comp_apply,Function.comp_apply,encode_scale,
    Photon.positive_end hw ha g,← (h.ends hw g z).2,decode_scale,decode_encode]

theorem unit_time (hT : s.A ≤ T) (z : Space) :
    forward s r hw (Photon.epoch r.o l (r.time T)) 1 z = flow s T z := by
  have hm := (Photon.dial_clock hw).range (h.nonneg T)
  let u : unitInterval := ⟨_,hm.1,hm.2.le⟩
  have hu : Photon.epoch r.o l (r.time T) = u := projIcc_val _ u
  rw [hu]
  simpa only [abs_one,Photon.scale_one,h.earlier hT] using
    massive h hw (u := u) one_ne_zero (h.nonneg T) rfl z

theorem unit_end (z : Space) : forward s r hw 1 1 z = finish s z := by
  simpa only [abs_one,Photon.scale_one] using massive_end h hw one_ne_zero z

theorem positive_deck (u : unitInterval) (ha : a ≠ 0) : DeckMap s.P (forward s r hw u a) := by
  intro k ξ z
  obtain ⟨y,rfl⟩ := (Photon.homothety (abs_ne_zero.mpr ha)).surjective z
  change forward s r hw u a (translate s.P k ξ (Photon.scale |a| y)) =
    translate s.P k ξ (forward s r hw u a (Photon.scale |a| y))
  rw [translate_scale]
  rcases Photon.readings hw 0 u with rfl | ⟨t,ht,hu,_⟩
  · rw [massive_end h hw ha,massive_end h hw ha,h.finish_deck hw,translate_scale]
  rw [massive h hw ha ht hu,massive h hw ha ht hu,flow_deck (h.after ht),translate_scale]

end
end Tidal.CausalMap
