import Tidal.Assembly.Pairing
import Tidal.Science.Risk
import Tidal.Science.Excursions

open Set Filter Topology Real
namespace Tidal.Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- The joint frequency of possible large absolute errors, in the same
pair of records as the change of bit statistics. -/
def Risks (N : Assembly δ d C σ u S) :=
  ∀ c l x y, let p := N.model c l
    let b := N.west l x
    let r := N.series l y
    Risk.Law (p.world 0).g b (r 0) (1/3) Ranks.coefficient ∧
    ∀ ε ∈ N.changes l, Risk.Law (p.world ε).g b (r ε) (2/3) (Ranks.coefficient^2)

theorem Aligned.risks (h : N.Aligned w) : N.Risks := by
  intro c l x y
  have p := h.pairing c l x y
  exact ⟨p.statistics.original.risk (p.here 0).toActual (p.there 0 (.inl rfl)).toActual,
    fun ε hε => (p.statistics.changes ε hε).risk
      (p.here ε).toActual (p.there ε (.inr hε)).toActual⟩

theorem Risks.relative (h : N.Risks) :
    ∀ c l x y, let p := N.model c l
      let b := N.west l x
      let r := N.series l y
      Risk.Relative (p.world 0).g b (r 0) Ranks.tail ∧
      ∀ ε ∈ N.changes l, Risk.Relative (p.world ε).g b (r ε) (fun s => Ranks.tail s^2) := by
  intro c l x y
  have hp : 0 < Ranks.coefficient := by
    unfold Ranks.coefficient
    have := log_pos (one_lt_two : (1:ℝ) < 2)
    positivity
  obtain ⟨h₁,h₂⟩ := h c l x y
  exact ⟨h₁.relative hp Ranks.one_third,fun ε he =>
    (h₂ ε he).relative (sq_pos_of_pos hp) Ranks.two_thirds⟩

end Tidal.Letter.Assembly
