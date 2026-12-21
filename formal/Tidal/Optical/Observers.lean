import Tidal.Optical.Alignment
import Tidal.Optical.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {a : Mark} {r x ρ : ℝ}

theorem aligned (hp : Flight o a p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧
      Tendsto (packet o a p) atTop (𝓝 |r|) ∧
      (r ≠ 0 → Alignment o a r (velocity o a p) ∧ Fast (velocity o a p)) := by
  let c := a.c+2*o.h o.a
  obtain ⟨g⟩ := exists_gauge hp.zero c
  have he : mark o c a.m a.k = a := by simp [c,mark]
  obtain ⟨b,hr,_⟩ := g.settles (m := a.m) (k := a.k) (p := p) (by rwa [he])
  refine ⟨b,hr,energy_limit o a hr,fun hn => ?_⟩
  have ha := alignment o a hr hn
  exact ⟨ha,ha.fast (fun _ ht => (Particle.unit ht a _ _).1) hn⟩

def beam (o : Orbit) (a : Mark) (v : Plane) :=
  let r := endpoint o a v 1
  let w := velocity o a (path o a v)
  r ≠ 0 ∧ sin (endpoint o a v 0) ≠ 0 ∧ Alignment o a r w ∧ Fast w

namespace Travel
variable {l : ℝ} (h : Travel o l)
include h

theorem regular_beam {v : Plane} (hv : endpoint o a v 1 ≠ 0 ∧ sin (endpoint o a v 0) ≠ 0) :
    beam o a v := by
  have u := alignment o a (tendsto_pi_nhds.mp (h.arrives a v) 1) hv.1
  exact ⟨hv.1,hv.2,u,u.fast (fun _ ht => (Particle.unit ht a _ _).1) hv.1⟩

theorem almost (a : Mark) : ∀ᵐ v ∂volume, beam o a v :=
  (h.generic a).mono fun _ hv => h.regular_beam hv

theorem joint (g : FinalGauge o c) :
    ∀ᵐ z : Space ∂volume, beam o (marks o c z.1) z.1.2 ∧
      Exact form (land g) (duration o c) z := by
  have he := population (polar o c) (h.momentum_volume g).1.snd (fun m => h.generic m)
  apply (Measure.quasiMeasurePreserving_fst.ae he).mono
  intro z hz
  have hv : beam o (marks o c z.1) z.1.2 := h.regular_beam hz
  exact ⟨hv,(h.through g (by rw [momentum_land]; exact hv.1)).2⟩

end Travel

end
end Tidal.Optical
