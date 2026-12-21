import Tidal.Radial.History
import Tidal.Preserve.Selection
import Tidal.Periods.Criterion
import Tidal.Tetrad.Population

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Radial
noncomputable section
open scoped NNReal

open Real Turn Geometry Quadrature
variable {R ω c θ K A T x C : ℝ} {v : Flux.Screen}
  {b : Marked.Base} {s f : Model} {o : Orbit}

open Weaver FreeFall

theorem existence (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2) (ha : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (hK : 0 < K) (hb : Regularity.Start (2*π/ω) b) (c θ : ℝ) :
    ∃ s o, Realizes R ω v c θ K b s ∧ History s o c θ ω ∧
      ∃ (X Y : ℕ → World) (U : ℕ → Set ℝ), ∃ (hX : ∀ n, Solution s.P (X n))
        (hY : ∀ n, Solution s.P (Y n)),
        (∀ n, Arrivals.Typical (change s (hX n))) ∧ Preserve.Covers s hX hY X U := by
  obtain ⟨s,hs,_⟩ := wellposed hR hω hn ha hK hb c θ
  obtain ⟨o,_,_,hh⟩ := hs.history hR hω hn ha
  exact ⟨s,o,hs,hh,Preserve.ending hh.initial⟩

/-- A common exceptional set for the return laws, finite travel
and prescription with the original limiting geodesic labels. -/
def Laws (R ω : ℝ) (v : Flux.Screen) :=
  ∃ o : Orbit, o.a = 0 ∧ State.chart o 0 = chart R ω v ∧
  ∃ C ≥ 1, Generic.Survey o C ∧
  ∀ c θ K b, 0 < K → Regularity.Start (2*π/ω) b →
    ∃ s, Realizes R ω v c θ K b s ∧ History s o c θ ω ∧
      Returns.Statistics s (Returns.base o (log ω) c θ) C ∧ Periods.finiteTravel s ∧
      (∀ μ, ∀ᵐ q ∂volume, Oscillates s μ q ∧
        Tetrad.Typical s (Returns.base o (log ω) c θ) C μ q) ∧
      ∃ (Y : ℕ → World) (U : ℕ → Set ℝ), ∃ hY : ∀ n, Solution s.P (Y n),
        Preserve.Covers s (X := fun _ => s.g) (fun _ => s.solution) hY (fun _ => s.g) U

theorem laws (hR : 0 < R) (hω : 0 < ω) (hn : 0 < v 2)
    (h : Returns.Sample (-log R) (log ω) (chart R ω v)) : Laws R ω v := by
  obtain ⟨o,h₀,he⟩ := h.exists_orbit
  obtain ⟨C,hC,hg⟩ := h.typical
  obtain ⟨hs,hh⟩ := hg o h₀ he
  refine ⟨o,h₀,he,C,hC,hs,?_⟩
  intro c θ K b hK hb
  have ha : Flux.Active (chart R ω v) := he ▸ Flux.active_chart h₀ le_rfl
  obtain ⟨s,hv,_⟩ := wellposed hR hω hn ((active ..).mp ha) hK hb c θ
  have hi := ((realizes_iff hR hω hn).mp hv).initial ((congrArg (State.chart o) h₀).trans he)
  have hr := history hi h₀
  have hs' := (hh s c θ hi).2
  exact ⟨s,hv,hr,hs',(Periods.finiteTravel_iff hr.radial).mpr (Tetrad.travel hs),
    fun μ => (hs'.flights μ).and (Tetrad.plane hr.radial hs μ),Preserve.original hi hs⟩

theorem population (hR : 0 < R) (hω : 0 < ω) :
    ∀ᵐ v : Flux.Screen ∂volume, 0 < v 2 → Laws R ω v := by
  filter_upwards [Returns.population (-log R) (log ω)] with v hv hn
  exact laws hR hω hn (hv hn)

theorem zeros (hR : 0 < R) (hω : 0 < ω) :
    ∀ᵐ v : Ribbon.Datum ∂volume, 0 < v 1 → Laws R ω ![0,v 0,v 1,v 2] := by
  filter_upwards [Returns.crossing (-log R) (log ω)] with v hv hn
  exact laws hR hω hn (hv hn)

end
end Tidal.Radial
