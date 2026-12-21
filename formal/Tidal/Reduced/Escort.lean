import Tidal.Reduced.Causal
import Tidal.Reduced.Support

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon
open Pilot
variable {m : Charge} {α β : ℝ → Plane} {D D' : Pilot.System P} {w : ℝ} {p₀ : Plane}

def Flies (g : World) (m : Charge) (A B : ℝ) (α : ℝ → Plane) :=
  ∀ s ∈ Icc A B, Flight (metric g m) α s

def WithObserver (g G : World) (A B : ℝ) (α : ℝ → Plane) :=
  ∀ s ∈ Icc A B, (g.record s).Germ (G.record s) (α s 0)

/-- The domain of dependence at a moving observer involves
two copies of the travel budget. -/
theorem escort (hR : Remaining R V) (h : Solution P g) (H : Solution P' G)
    (hm : 0 < m.twist) (hv : ∀ t ∈ Icc A B, ∀ y, AreaWave.a g.v (t,y) ≤ V t)
    (hf : Flies g m A B α)
    (he : ∀ y, |y-α A 0| ≤ 2*R A → full g (A,y) = full G (A,y)) :
    WithObserver g G A B α ∧ Flies G m A B α := by
  have hh : WithObserver g G A B α := by
    intro s hs
    have hu := flight hR (valid h hm) hv hf hs
    exact forward hR h H hv he hs (by linarith only [hu,hR.pos s])
  refine ⟨hh,fun s hs => ?_⟩
  unfold Flight
  rw [← drive_eq h H hm (hh s hs)]
  exact hf s hs

def track (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist)
    (A : ℝ) (p : Plane) (t : ℝ) := (model h hp hm).launch A t p

@[simp] theorem launch (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist)
    (A : ℝ) (p : Plane) : track h hp hm A p A = p :=
  (model h hp hm).launch_start A p

theorem track_flies (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist) (B : ℝ) (p : Plane) :
    Flies g m A B (track h hp hm A p) :=
  fun _ hs => (model h hp hm).flight hs.1 p

theorem Flies.unique (hf : Flies g m A B α) (h : Solution P g) (hp : 0 < P) (hm : 0 < m.twist)
    (hs : s ∈ Icc A B) : track h hp hm A (α A) s = α s :=
  (model h hp hm).unique hs.1 (fun t ht => hf t (Icc_subset_Icc_right hs.2 ht))

theorem comparison (hR : Remaining R V) (h : Solution P g) (H : Solution P' G)
    (hp : 0 < P) (hp' : 0 < P') (hm : 0 < m.twist)
    (hv : ∀ t ∈ Icc A B, ∀ y, AreaWave.a g.v (t,y) ≤ V t)
    (he : ∀ y, |y-p₀ 0| ≤ 2*R A → full g (A,y) = full G (A,y)) :
    WithObserver g G A B (track H hp' hm A p₀) ∧
      EqOn (track H hp' hm A p₀) (track h hp hm A p₀) (Icc A B) := by
  obtain ⟨hc,hf⟩ := escort hR h H hm hv (track_flies h hp hm B p₀) (by simpa using he)
  have hu : EqOn (track H hp' hm A p₀) (track h hp hm A p₀) (Icc A B) := by
    intro s hs
    simpa using hf.unique H hp' hm hs
  exact ⟨fun s hs => by rw [hu hs]; exact hc s hs,hu⟩

end
end Tidal.Reduced
