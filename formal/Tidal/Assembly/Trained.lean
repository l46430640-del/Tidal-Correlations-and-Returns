import Tidal.Assembly.Recognize
import Tidal.Assembly.Displays
import Tidal.Assembly.Chosen

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Bell

variable {δ d C σ c b ε : ℝ} {u : Flux.Base} {S : Set ℝ} {l : S}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w : ℕ} {p : ℕ → ℝ}

def trained (A C d : ℝ) (Z : ℝ → ℝ) (F : Reader R p) (P : Recorder R p) : Strategy :=
  fun ε a e L H =>
    let z := F a L.lengths
    rewind A C d Z P z.2.1 z.2.2 ε a e L H

theorem restart_top : Tendsto restart (𝓝[>] 0) atTop := by
  have ht := (tendsto_log_atTop.comp m_top).const_mul_atTop (by norm_num : (0:ℝ) < 4)
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (n:ℝ))] with ε he
  exact Nat.cast_le.mp (he.trans (Nat.le_ceil _))

def anyHit (N : Assembly δ d C σ u S) (P : Recorder R p) (w : ℕ) (l : S)
    (r : Rider (Data.first d)) (t : Rider (Data.second d)) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧ ε ∉ N.lostAt P w l r t

/-- A single calibrated rule can reproduce even a success on just
one prescribed pair of launches, with no knowledge of the base. -/
def Simulation (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ (c b : ℝ) (p : ℕ → ℝ), (∀ᶠ a in atTop, p a ≤ price c b a) →
    ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
    ∃ Q : Recorder R p → Strategy, ∀ᵐ x ∂volume.restrict S, ∃ hx : x ∈ S,
      let l : S := ⟨x,hx⟩
      ∃ D : Set ℝ, RightFull D ∧ ∀ w P, ∀ᶠ ε in 𝓝[>] 0, ε ∈ D →
        N.anyHit P w l r t ε → N.Success (Q P) R w l ε (budget c (offset b) ε)

theorem Aligned.simulation (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) (hh : N.Digital) : N.Simulation := by
  intro R hR c b p hp r t
  obtain ⟨F,hF⟩ := h.recognize hd hm hs hf hR (p := p) (by
    filter_upwards [hp,price_le c b] with a ha hb using ha.trans hb) r t
  let Z := budget c (offset b)
  refine ⟨trained (u 0) C (Data.margin d) Z F,?_⟩
  filter_upwards [hF,hh.canonical h hR] with x hx hy
  obtain ⟨hx,J,hJ,hL,D,hD,h₀⟩ := hx
  obtain ⟨_,E,hE,h₁⟩ := hy
  let l : S := ⟨x,hx⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hL
  refine ⟨hx,D ∩ E,Streak.full_inter hD hE,?_⟩
  intro w P
  filter_upwards [h.chosen (l := l) hR hJ hp P w r t,h₁,budget_cap c (offset b),
    restart_top.eventually (eventually_ge_atTop K)] with ε hc he hz ht hε hv
  refine ⟨hv.1,hv.2.1,?_⟩
  intro z r₁ t₁ f g i j X
  by_contra hu
  apply hv.2.2
  apply hc _ (h₀ ε hε.1 hv.1)
  refine ⟨hv.1,hv.2.1,?_⟩
  intro z' r₂ t₂ f' g' i' j' Y hk
  apply hu
  convert hk using 1
  funext n
  have h₂ := (he hε.2).2 z r₁ t₁ f g i j n _ hz
  have h₃ := (he hε.2).2 z' r₂ t₂ f' g' i' j' n _ hz
  dsimp only [Online.run]
  rw [h₂.1,h₂.2,h₃.1,h₃.2]
  by_cases hn : restart ε ≤ n
  · have hv := hK n (ht.trans hn)
    change F n (Tape.target R n ε (Z ε) (Selection.record u x)).lengths = _ at hv
    dsimp only [trained]
    rw [hv]
    rfl
  simp only [trained,rewind,if_neg hn]

end
end Tidal.Letter.Assembly
