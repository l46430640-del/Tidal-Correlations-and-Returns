import Tidal.Science.Actual
import Tidal.Finite.Detector

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The amplitude neighbourhood precedes all choices of the
observer, including the initial Lorentz factor. -/

variable {δ d C σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem Family.prefixes (p : Family δ d C σ l c u D) (N : ℕ) :
    ∃ B > u 0, ∃ r > 0, ∀ ε : ℝ, |ε| < r → ∀ y ∈ Data.second d, ∀ w : Particle.Velocity, w.unit →
      Finite.Observed (p.world ε).g (u 0) B (Selection.record u l) N y w := by
  have ha := p.experiment.base.1
  have hb := controlled p.setup.family p.selection.base ha
  obtain ⟨j,hj⟩ := Timing.chain p.setup.family p.selection.base ha
  have ht := Finite.perturb ha hb (p.setup.accurate _ hb ha.T_eq.symm)
    (p.separated _ hb ha.T_eq.symm) (j N)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨Finite.levelAt (p.f 0) (j N),?_,r,hr,fun ε he y hy w hw => ?_⟩
  · have hk := ((p.f 0).starts (j N)).trans (Pulse.top (p.f 0) (j N)).1.1.le
    have hs : (p.f 0).o.a < crest (p.f 0) (j N)+1/2 := by linarith
    rw [← Domain.launch_T ha]
    exact (p.f 0).o.T_strict (mem_Ici.mpr le_rfl) hs.le hs
  obtain ⟨a,ha,hq⟩ := h (show dist ε 0 < r by simpa [Real.dist_eq])
  exact Finite.evaluate p.setup.toSetup hj ha hq (p.world ε) hy hw

end
end Tidal.Letter
