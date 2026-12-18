import Tidal.Science.Readings
import Tidal.Science.Adaptive
import Tidal.Science.Torus
open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Selection Data Torus
variable {δ d C σ l c x y : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}
  {v t : Particle.Velocity}

namespace Family
variable {p : Family δ d C σ l c u D}
variable {b : Logbook (u 0) C (Selection.record u l)}
  {r : ∀ ε, Logbook (u 0) C (phases u l D ε)}

structure Pairing (p : Family δ d C σ l c u D) (w : ℕ → ℕ → ℝ)
    (x y : ℝ) (v t : Particle.Velocity)
    (b : Logbook (u 0) C (Selection.record u l))
    (r : ∀ ε, Logbook (u 0) C (phases u l D ε)) : Prop extends p.Report w x y v t b r where
  here_all : ∀ ε, ∀ f : Axes b, Readings (p.world ε).g f
  there_all : ∀ ε, ε = 0 ∨ ε ∈ D → ∀ f : Axes (r ε), Readings (p.world ε).g f
  adaptive_law : ∀ ε ∈ D, ∀ k : ℕ, ∀ ρ > 0, ∃ η > 0, ∀ᶠ N : ℕ in atTop,
    Adaptive b (r 0) k ρ η N Ranks.diagonal True ∧
      Adaptive b (r ε) k ρ η N Deviation.invariant False
  disconnected : ∀ ε, ε = 0 ∨ ε ∈ D → ∀ i ≥ 0, ∀ j ≥ 0, ∀ a e : Group2,
    ¬p.communicates_on ε (Torus.event (b.point i) a) (Torus.event ((r ε).point j) e) ∧
    ¬p.communicates_on ε (Torus.event ((r ε).point j) e) (Torus.event (b.point i) a)

theorem Report.pairing (h : p.Report w x y v t b r)
    (hr : Ready (u 0) C d)
    (hp : ∀ ε ∈ D, Protected (Selection.record u l,phases u l D ε)) :
    p.Pairing w x y v t b r := by
  have law := p.selection.law
  obtain ⟨S,hs,hx,hy⟩ := law.control
  obtain ⟨_,_,h₀⟩ := law.exists
  obtain ⟨a,e⟩ := h.warnings hr
  refine ⟨h,fun ε => (h.here ε).readings a h₀.left hs hx,?_,?_,?_⟩
  · intro ε hε
    apply (h.there ε hε).readings (e ε) _ hs
    · rcases hε with rfl|hε
      · rwa [law.zero]
      exact hy _ hε
    rcases hε with rfl|hε
    · rw [law.zero]
      exact h₀.left
    exact (law.perturbed _ hε).right
  · intro ε hε k ρ hρ
    have aux {z : ℝ} (d₀ : Logbook (u 0) C z) (hz : z = Selection.record u l) :
        ∃ η > 0, ∀ᶠ N : ℕ in atTop, Adaptive b d₀ k ρ η N Ranks.diagonal True ∧
          Adaptive b (r ε) k ρ η N Deviation.invariant False := by
      subst z
      exact adaptive b (r ε) d₀ (hp _ hε) k hρ
    exact aux (r 0) law.zero
  intro ε hε i hi j hj
  exact p.compact_isolation h.printed.1 (h.printed.2 ε) hε hi hj

end Family

end
end Tidal.Letter
