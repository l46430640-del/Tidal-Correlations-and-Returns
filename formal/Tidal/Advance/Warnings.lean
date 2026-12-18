import Tidal.Advance.Markers
import Tidal.Science.Census

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Selection Data

/-! Every negative crossing announces whether the same sweep contains
a second crossing. The threshold time is chosen before the observers. -/

variable {A C x y d δ σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

def Logbook.Warnings (b : Logbook A C x) :=
  ∀ i, b.w.initial ≤ i → signals b.a i (body b.a b.θ (b.w.hit i))

def Ready (A C d : ℝ) :=
  ∀ w : Scan C (margin d), A ≤ w.a.T (w.j-1) →
    Tides.passage w.pose → signals w.a w.j w.pose

theorem Ready.warnings (h : Ready A C d) (b : Logbook A C x)
    (hf : ∀ t ≥ b.a.o.a, margin d ≤ |sin (b.θ t)|) : b.Warnings := by
  intro i hi
  have hp := b.record.hit i hi
  let w : Scan C (margin d) :=
    ⟨b.a,i,b.track.toControlled,b.w.hit i,b.θ (b.w.hit i),hp.1,hf _ (active hp.1)⟩
  exact h w (b.initial.ge.trans (b.a.time_mono.monotone (Nat.zero_le _))) hp.2

theorem ready_late {δ d : ℝ} (C : ℝ) (hd : Arcs δ d) :
    ∀ᶠ A : ℝ in atTop, Ready A C d := by
  obtain ⟨B,h⟩ := markers C hd.buffer
  filter_upwards [eventually_ge_atTop B] with A ha w hw using h w (ha.trans hw)

namespace Experiment
variable (e : Experiment δ d C σ l c u D)

theorem left_warnings (hr : Ready (u 0) C d)
    {b : Logbook (u 0) C x} (h : e.Left b) : b.Warnings := by
  have ha : Launch b.a (datum u l) := h.1.symm ▸ e.base.1
  have hθ : b.θ b.a.o.a ∈ Data.first d := by rw [b.geodesic.zero]; exact h.2
  apply hr.warnings
  intro t ht
  exact le_trans (by linarith [(e.setup.left ha hθ b.path ht).1,e.setup.arcs.buffer])
    (le_abs_self _)

theorem right_warnings (hr : Ready (u 0) C d)
    {ε : ℝ} {b : Logbook (u 0) C y} (h : e.Right ε b) : b.Warnings := by
  have ha : Launch b.a (datum u (l+step D ε)) := h.1.symm ▸ (e.train ε).1
  have hθ : b.θ b.a.o.a ∈ Data.second d := by rw [b.geodesic.zero]; exact h.2
  apply hr.warnings
  intro t ht
  exact le_trans (by linarith [(e.setup.right ha hθ b.path ht).1,e.setup.arcs.buffer])
    (neg_le_abs _)

end Experiment

end
end Tidal.Letter
