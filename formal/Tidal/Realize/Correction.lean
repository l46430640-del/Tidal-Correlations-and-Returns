import Tidal.Realize.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}

def outputs (A : α → ℝ) (u : α × ℝ → Domain m → State)
    (π : α → Params m) (i : α) (j : Option Field) : ℝ → ℝ :=
  onLine (reading A u j i) (π i)

def Realized (d : Vector m) (v : Option Field → ℝ → ℝ) :=
  ∀ j, iteratedDeriv (order j) (v (name j)) 0 = d j

structure Solved (h : Input s A d δ G) (u : α × ℝ → Domain m → State)
    (Q : α × ℝ → Domain m → ℂ) (π : α → Params m) : Prop where
  solution : LocalWave.Continuation h.late h.start.central.adjust.margins
    (axis (Params m)) (Track.target (family d) A m) u Q
  small : Tiny s A π
  real : ∀ᶠ i in s.l, Disk.IsReal (π i)
  realized : ∀ᶠ i in s.l, Realized (d i) (outputs A u π i)

namespace Input
variable (h : Input s A d δ G)
include h

theorem tameness
    (hm : LocalWave.Match s (realSlice m) A (LocalWave.fields u A) (Track.target (family d) A m))
    (j : Option Field) : Datum s (realSlice m) (reading A u j) :=
  (h.correct_reading hm j).datum (h.datum j)

theorem small_error
    (hm : LocalWave.Match s (realSlice m) A (LocalWave.fields u A) (Track.target (family d) A m))
    (j : Index m) :
    Rapid s A (fun i p => jetMap (fun l => reading A u (name l)) order i p j -
      (embed (d i) j + p j)) :=
  match_jet (u := reading A u (name j)) (v := value d A (name j)) h.late
    (h.datum (name j)).tame (h.correct_reading hm (name j)).rapid (order j) (h.jet j)

/-- Prescribe all five jets and the central twist by one exponentially
small real change to the whole family on the infinite ray. -/
theorem solve : ∃ u Q π, Solved h u Q π := by
  obtain ⟨u,Q,hu⟩ := h.start.global
  have hd := h.tameness hu.initial
  have hr : ∀ j : Index m, RealFamily s (reading A u (name j)) :=
    fun j => (hd (name j)).real.mono fun _ hz h₁ h₂ => hz ⟨h₁,h₂⟩
  obtain ⟨π,hπ,h'⟩ := exact_jets (k := @order m) (f := fun l => reading A u (name l))
    (d := fun i => embed (d i)) h.late (.of_forall fun _ => embed_real _)
      (fun j => (hd (name j)).tame) hr (h.small_error hu.initial)
  exact ⟨u,Q,π,hu,hπ,h'.mono fun _ hi => hi.1,h'.mono fun _ hi => hi.2.2⟩

end Input

namespace Solved
variable {h : Input s A d δ G} (q : Solved h u Q π)
include q

theorem datum (j : Option Field) : Datum s (realSlice m) (reading A u j) :=
  h.tameness q.solution.initial j

theorem bounds (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.l, ∀ j : Option Field, ∀ x : ℝ, |x| ≤ Real.exp (-ε*A i) →
      ∀ n ≤ k, |iteratedDeriv n (outputs A u π i j) x| ≤ Real.exp (ε*A i) :=
  eventually_all.mpr fun j => (q.datum j).tame.real_bounds h.late q.small k hε

end Solved

end
end Tidal.Realize
