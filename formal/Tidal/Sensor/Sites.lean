import Tidal.Science.Pairing
import Tidal.Sensor.Single

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

open Selection Sensor
variable {δ d C σ l c η : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem Family.Pairing.sites {p : Family δ d C σ l c u D} {w x y v t b r}
    (z : p.Pairing w x y v t b r)
    (ε : ℝ) (he : ε = 0 ∨ ε ∈ D) :
    (Clear (Data.margin d) b ∧ Actual (p.world ε).g b) ∧
    (Clear (Data.margin d) (r ε) ∧ Actual (p.world ε).g (r ε)) := by
  have hl : Clear (Data.margin d) b := by
    have ha : Launch b.a (datum u l) := z.printed.1.1.symm ▸ p.experiment.base.1
    have hθ : b.θ b.a.o.a ∈ Data.first d := by rw [b.geodesic.zero]; exact z.printed.1.2
    intro t ht
    refine le_trans ?_ (le_abs_self _)
    linarith only [(p.setup.left ha hθ b.path (b.geodesic.zero.le.trans ht)).1,p.setup.arcs.buffer]
  have hr (ε) : Clear (Data.margin d) (r ε) := by
    have ha : Launch (r ε).a (datum u (l+step D ε)) :=
      (z.printed.2 ε).1.symm ▸ (p.experiment.train ε).1
    have hθ : (r ε).θ (r ε).a.o.a ∈ Data.second d := by
      rw [(r ε).geodesic.zero]; exact (z.printed.2 ε).2
    intro t ht
    refine le_trans ?_ (neg_le_abs _)
    linarith only [(p.setup.right ha hθ (r ε).path ((r ε).geodesic.zero.le.trans ht)).1,
      p.setup.arcs.buffer]
  exact ⟨⟨hl,(z.here ε).toActual⟩,hr ε,(z.there ε he).toActual⟩

theorem Law.controls {x : ℝ} {Y : ℝ → ℝ} (p : Law x Y D) :
    ∃ S, Watch.Regular S ∧ x ∈ S ∧ ∀ ε, ε = 0 ∨ ε ∈ D → Y ε ∈ S := by
  obtain ⟨S,hr,hx,hy⟩ := p.control
  refine ⟨S,hr,hx,?_⟩
  rintro ε (rfl|he)
  · rwa [p.zero]
  exact hy _ he

end
end Tidal.Letter
