import Tidal.Science.Spacetime
import Tidal.Torus.Signal
import Tidal.Torus.Arcs

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The compact quotient with its actual length and causal relation. -/

namespace Family
open Torus
variable {δ d C σ l c x y ε t s : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)
  {b : Logbook (u 0) C x} {r : Logbook (u 0) C y}

theorem proper_arcs (ε : ℝ) :
    let m := Torus.length (p.world ε).regular (Data.area_pos u)
    (1-δ)*m univ < m (Torus.base '' Data.first d ∪ Torus.base '' Data.second d) :=
  Torus.cover (p.world ε).regular (p.geometry.metric ε) p.setup.arcs

def communicates_on (ε : ℝ) := sends (p.world ε).regular

theorem compact_cones (he : ε = 0 ∨ ε ∈ D) {z w : Space} {a e : Event}
    (hz : z.1 ∈ Torus.base '' Data.first d) (hw : w.1 ∈ Torus.base '' Data.second d)
    (ha : p.communicates_on ε (u 0,z) a) (hb : p.communicates_on ε (u 0,w) e) :
    ¬p.communicates_on ε a e ∧ ¬p.communicates_on ε e a := by
  obtain ⟨i,hi,ei⟩ := hz
  obtain ⟨j,hj,ej⟩ := hw
  obtain ⟨v,hv⟩ := represent a
  obtain ⟨q,hq⟩ := represent e
  have h : p.communicates ε (u 0,i) v := sends.reaches ha ⟨rfl,ei⟩ hv
  have k : p.communicates ε (u 0,j) q := sends.reaches hb ⟨rfl,ej⟩ hq
  obtain ⟨_,_,h1,h2⟩ := p.cones he hi hj h k
  exact ⟨fun h => h1 (sends.reaches h hv hq),fun h => h2 (sends.reaches h hq hv)⟩

/-- Every event on either observer's orbit is causally isolated
from every event on the other orbit, including the launch slice. -/
theorem compact_isolation (h : p.experiment.Left b) (k : p.experiment.Right ε r)
    (he : ε = 0 ∨ ε ∈ D) (ht : 0 ≤ t) (hs : 0 ≤ s) (v w : Group2) :
    ¬p.communicates_on ε (event (b.point t) v) (event (r.point s) w) ∧
    ¬p.communicates_on ε (event (r.point s) w) (event (b.point t) v) := by
  obtain ⟨h1,h2⟩ := p.isolated h k he ht hs
  exact ⟨fun j => h1 (sends.reaches j (proj ..) (proj ..)),
    fun j => h2 (sends.reaches j (proj ..) (proj ..))⟩

end Family

end
end Tidal.Letter
