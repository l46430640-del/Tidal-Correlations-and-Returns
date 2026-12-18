import Tidal.Assembly.Rewind
import Tidal.Assembly.Still

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell
open Cluster (budget)

variable {δ d C σ c b ε ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S}
  {R J w : ℕ} {p : ℕ → ℝ}

/-- Keep the two launch positions and velocities fixed. All choices of
frame, initial shear and marker still fail on the very same steps. -/
def lostAt (N : Assembly δ d C σ u S) (P : Recorder R p) (w : ℕ) (l : S)
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) :=
  {ε ∈ N.changes l | N.Splits l ε ∧
    ∀ z (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
      let X := ((N.model z l).world ε).g
      ¬Online.Timely (observe P ε (f.signal X) (g.signal X) i j) w (N.positions l ε)}

def offset (b : ℝ) := b+2*log (1/Entropy.h)+1

theorem Aligned.chosen (h : N.Aligned v) (hR : 1 < R)
    (hz : Locked R p (u 0) C (Data.margin d) (Selection.record u l) J)
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) (P : Recorder R p) (w : ℕ)
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) :
    let Z := budget c (offset b)
    let Q := rewind (u 0) C (Data.margin d) Z P (opening (N.west l r) R p J)
      (opening (N.east l t) R p J)
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ N.defeated (fun ε => Online.run Q R ε (Z ε)) w l →
      opening (N.series l t ε) R p J = opening (N.east l t) R p J →
      ε ∈ N.lostAt P w l r t := by
  intro Z Q
  let a := N.model 0 l
  have he := (prefix_data a).and ((restart_le a w).and (buys a w hp))
  filter_upwards [(eventually_nhdsWithin_iff.mp he).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with ε he
  rintro ⟨ht,hs,hq⟩ h₀
  obtain ⟨⟨hx,hy,ha,_⟩,hr,hb⟩ := he ht
  refine ⟨ht,hs,?_⟩
  intro z f g i j _ hv
  have hpair := h.pairing z l r t
  obtain ⟨h₁,h₂⟩ := h.signals ht z r t f g
  have hf := tracked (hpair.here_all ε f) i h₁
  have hg := tracked (hpair.there_all ε (.inr ht) g) j h₂
  have hi := actual ((N.model z l).left (h.left z l r) ε)
  have hj := actual ((N.model z l).right (h.right z l t ε) (.inr ht))
  have h' := rewind_timely P Z hz hR hx hy ha hf hg hr hb hv
  rw [opening_eq hi (hpair.here_all ε f),opening_eq hj (hpair.there_all ε (.inr ht) g),h₀] at h'
  exact hq z r t f g i j h'

end
end Tidal.Letter.Assembly
