import Tidal.Projection.Ranks
import Tidal.Projection.Interval

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant Letter
open Liouville Particle.Sky Tidal.Data
variable {A C x c : ℝ} {b : Logbook A C x} {s : Scale ℕ} {f : ℕ → ℝ}

variable {X : Core s.K} {h z n : s.K}

open Tilt

theorem orient (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i)
    (p : View s (fun _ => b.a) b.j X f (b.θ ∘ f) h z)
    (M : Sample s (here b f) n X.H 0 X.P h z) :
    ∃ u v w a d, Ranked u v w a d ∧
      MRead s (fun i => Tides.A (here b f i)) (diag u v w) := by
  obtain ⟨hu,h₁,h₂,hw⟩ := Tilt.angles r hf p M
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨hs,hn,hh⟩ := positions M p.sweep hz
    (c := X.α) (d := X.β) (.inl ⟨rfl,rfl⟩)
  have ht := (Tilt.control rfl hu h₁ h₂ hw).1
  have h' := Guard.fit_pair hs rfl hu h₁ le_rfl (h₁.trans h₂) ht
  have hg : ns (side X.H X.P h z X.β) < ns (side X.H X.P h z X.α) := by
    rw [Precision.leg p.sweep p.unit (.inl rfl),Precision.leg p.sweep p.unit (.inr rfl)]
    exact mul_lt_mul_of_pos_left (p.sweep.gaps.1.trans p.sweep.gaps.2)
      (Precision.common_pos p.sweep p.unit)
  rcases hn with hn|hn
  · exact ⟨_,_,_,_,_,⟨h'.1,.inl ⟨rfl,rfl⟩,hu,h₁,h₂,hg,hw⟩,axes M p.sweep hn hh⟩
  exact ⟨_,_,_,_,_,⟨h'.2,.inr ⟨rfl,rfl⟩,hu,h₁,h₂,hg,hw⟩,
    axes M p.sweep hn ((add_comm ..).trans hh)⟩

end
end Tidal.Projection
