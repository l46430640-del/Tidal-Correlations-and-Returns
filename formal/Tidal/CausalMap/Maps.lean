import Tidal.CausalMap.Chart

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

def conjugate (s : Model) (r : Reference) (F : Space → Space) :=
  decode s r ∘ F ∘ encode s r

def forward (s : Model) (r : Reference) (hw : Travel r.o l) (u : unitInterval) (a : ℝ) :=
  conjugate s r (Photon.evolve hw r.offset u a)

def reverse (s : Model) (r : Reference) (hw : Travel r.o l) (u : unitInterval) (a : ℝ) :=
  conjugate s r (Photon.inverse hw r.offset u a)

variable (s r) (hw : Travel r.o l) (u : unitInterval) (a : ℝ)

theorem encode_forward (z : Space) :
    encode s r (forward s r hw u a z) = Photon.evolve hw r.offset u a (encode s r z) :=
  encode_decode ..

theorem encode_reverse (z : Space) :
    encode s r (reverse s r hw u a z) = Photon.inverse hw r.offset u a (encode s r z) :=
  encode_decode ..

theorem left : Function.LeftInverse (reverse s r hw u a) (forward s r hw u a) := by
  intro x
  rw [reverse,conjugate,Function.comp_apply,Function.comp_apply,encode_forward,
    Photon.two_sided hw r.offset u a (encode s r x),decode_encode]

theorem right : Function.RightInverse (reverse s r hw u a) (forward s r hw u a) := by
  intro x
  rw [forward,conjugate,Function.comp_apply,Function.comp_apply,encode_reverse,
    Photon.right,decode_encode]

theorem live (z : Space) : forward s r hw u a z ∈ alive a ↔ z ∈ alive a := by
  rw [← encode_live s r a (forward _ _ _ _ _ _),encode_forward,Photon.live_iff,encode_live]

theorem reverse_live (z : Space) : reverse s r hw u a z ∈ alive a ↔ z ∈ alive a := by
  rw [← live s r hw u a (reverse _ _ _ _ _ _),right s r hw u a z]

theorem fixed (hz : z ∉ alive a) : forward s r hw u a z = z := by
  simp only [forward,conjugate,Function.comp_apply,Photon.evolve,encode_live,hz,if_false,decode_encode]

theorem conserved (z : Space) : (forward s r hw u a z).1.1 = z.1.1 := by
  change pull r (Photon.evolve hw r.offset u a (encode s r z)).1.1 = z.1.1
  rw [Photon.projection]
  exact pull_push ..

end
end Tidal.CausalMap
