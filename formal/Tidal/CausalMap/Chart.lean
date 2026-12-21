import Tidal.Photon.Homeo
import Tidal.Transport.Deck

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

theorem live_scale (ha : b ≠ 0) (a : ℝ) (z : Space) :
    Photon.scale b z ∈ alive a ↔ z ∈ alive a := by
  simp [alive,Photon.scale,ha]

theorem encode_live (s : Model) (r : Reference) (a : ℝ) (z : Space) :
    encode s r z ∈ alive a ↔ z ∈ alive a := by
  have hi : push r z.1.1 = 0 ↔ z.1.1 = 0 := by
    constructor
    · intro he
      rw [← pull_push r z.1.1,he]
      ext i; fin_cases i <;> simp [pull]
    rintro he
    rw [he]
    ext i; fin_cases i <;> simp [push]
  change (a ≠ 0 ∨ push r z.1.1 ≠ 0 ∨ scale s r*(z.1.2 1-shift s z.1.1 (z.1.2 0)) ≠ 0) ↔ _
  simp only [ne_eq,hi]
  by_cases hm : z.1.1 = 0
  · simp [hm,shift,alive,(scale_pos s r).ne']
  simp [hm,alive]

theorem decode_live (s : Model) (r : Reference) (a : ℝ) (z : Space) :
    decode s r z ∈ alive a ↔ z ∈ alive a := by
  rw [← encode_live s r a (decode s r z),encode_decode]

theorem encode_scale (s : Model) (r : Reference) (b : ℝ) (z : Space) :
    encode s r (Photon.scale b z) = Photon.scale b (encode s r z) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  all_goals ext i; fin_cases i <;> simp [encode,launch,inject,push,Photon.scale,shift]
  all_goals ring

theorem decode_scale (s : Model) (r : Reference) (b : ℝ) (z : Space) :
    decode s r (Photon.scale b z) = Photon.scale b (decode s r z) := by
  apply (chart s r).injective
  change encode s r _ = encode s r _
  rw [encode_scale,encode_decode,encode_decode]

theorem translate_scale (b P : ℝ) (k : ℤ) (ξ : Plane) (z : Space) :
    translate P k ξ (Photon.scale b z) = Photon.scale b (translate P k ξ z) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  ext i
  fin_cases i
  · rfl
  change b*z.1.2 1 + 0 = b*(z.1.2 1 + 0)
  rw [add_zero,add_zero]

end
end Tidal.CausalMap
