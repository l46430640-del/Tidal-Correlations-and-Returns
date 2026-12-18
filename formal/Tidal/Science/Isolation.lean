import Tidal.Science.Family
import Tidal.Causal.Reach

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Selection
namespace Family
variable {δ d C σ l c x y ε t s : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)
  {b : Logbook (u 0) C x} {r : Logbook (u 0) C y}

def communicates (ε : ℝ) := Causal.reaches (p.world ε).regular (u 0)

/-- Even the two causal cones are disjoint. Travel along each segment
can be absolutely continuous, with the causal condition only a.e. -/
theorem cones (he : ε = 0 ∨ ε ∈ D) (hx : x ∈ Data.first d) (hy : y ∈ Data.second d)
    {a b : Weaver.Point}
    (h : p.communicates ε (u 0,x) a) (k : p.communicates ε (u 0,y) b) :
    Domain.Clear 1 (Data.margin d) a ∧ Domain.Clear (-1) (Data.margin d) b ∧
    ¬p.communicates ε a b ∧ ¬p.communicates ε b a := by
  have hl := p.selection.base
  have hr := p.selection.all ε
  rw [show step D ε = ε by rcases he with rfl|h <;> simp [step, *]] at hr
  obtain ⟨ha,hb⟩ := Causal.cones p.setup.toSetup (p.world ε).evolves hl hr hx hy h k
  exact ⟨ha,hb,Causal.isolated p.setup.toSetup (p.world ε).evolves hl hr hx hy h k⟩

theorem isolated (h : p.experiment.Left b) (k : p.experiment.Right ε r) (he : ε = 0 ∨ ε ∈ D)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ¬p.communicates ε (b.point t) (r.point s) ∧
    ¬p.communicates ε (r.point s) (b.point t) :=
  (p.cones he h.2 k.2 (Causal.include_path (b.connected (p.left h ε) ht))
    (Causal.include_path (r.connected (p.right k he) hs))).2.2

end Family

end
end Tidal.Letter
