import Tidal.Assembly.Joint
import Tidal.Bell.Rings
import Tidal.Bell.Prices

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Cluster (budget)
open Bell (roundAt price)
open Spelling (peak)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

def due (N : Assembly δ d C σ u S) (w : ℕ) (l : S) (ε : ℝ) :=
  min (N.positions l ε).1 (N.positions l ε).2-w

def Supplied (N : Assembly δ d C σ u S) (B η : ℝ) (J w : ℕ)
    (p : ℕ → ℝ) (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    Bell.Ready (u 0) C (Data.margin d) B η (Selection.record u l)
      (Selection.record u (N.rate l ε)) J w (p (N.due w l ε))

def Offers (N : Assembly δ d C σ u S) (B η : ℝ) (J : ℕ) :=
  ∀ w k : ℕ, 0 < k → ∀ c : ℝ, 2*((w:ℝ)+k) < c → ∀ b : ℝ,
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > 6/5*peak k,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | N.Supplied B η J w (price c b) ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (α*r)

theorem supply (J w k L : ℕ) (l : S) (c b : ℝ) :
    ∀ᶠ ε in 𝓝[N.changes l] 0, ε ∈ N.changes l → N.Splits l ε →
      Deadline.Clear (u 0) C (Data.margin d) B η (Selection.record u l)
        (Selection.record u (N.rate l ε)) ε (budget c (b+2*log (1/Entropy.h)-1) ε)
        (Deadline.extraFee L) w (w+k) →
      (N.positions l ε).1 ≤ (N.positions l ε).2+L →
      N.linkedOnes l ε < k+1 → N.Supplied B η J w (price c b) l ε := by
  have ha := Bell.later (N.model 0 l) w
  filter_upwards [(Bell.difference (N.model 0 l) w c b).eventually
    (Ioi_mem_nhds (sub_one_lt _)),
    ha.eventually (eventually_ge_atTop J),ha.eventually (Bell.price_le c b)]
    with ε hh hi hu he hs hv hl hk
  refine ⟨he,hs,Bell.ready hv hl hk hi ?_ hu⟩
  change budget c (b+2*log (1/Entropy.h)-1) ε ≤ price c b (roundAt u l (N.changes l) w ε)
  simp only [budget] at hh ⊢
  linarith only [hh]

theorem Lag.offers (hg : N.Lag)
    (ht : N.Prepares) (hc : N.Precision) (hη : 0 < η) : N.Offers B η J := by
  intro w k hk c hcost b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact hg.guide ht (B := B) hη N.linkedOnes
    (by have := Spelling.peak_pos (k+1); positivity : 0 ≤ 6/5*peak (k+1))
    (fun a _ hr => hc.matched a hr (Nat.succ_pos k)) hcost (b+2*log (1/Entropy.h)-1)
    (N.Supplied B η J w (price c b)) (fun l L => supply J w k L l c b)

theorem Supplied.mono {p q : ℕ → ℝ} (h : N.Supplied B η J w p l ε)
    (hp : p (N.due w l ε) ≤ q (N.due w l ε)) : N.Supplied B η J w q l ε :=
  ⟨h.1,h.2.1,h.2.2.mono hp⟩

theorem Supplied.images {p : ℕ → ℝ} (h : N.Supplied B η J w p l ε)
    (hR : 1 < R) (i j : Bool) {X Y Z : ℝ} (hz : p (N.due w l ε) ≤ Z)
    (ht : (N.model c l).Images η B ε (N.due w l ε) X Y) :
    Bell.read J (N.due w l ε) Z (Grid.read R Z i X) (Grid.read R Z j Y) =
      some (N.positions l ε) := by
  have hv := ht.values (.inr h.1)
  exact h.2.2.answer Z hz _ _ (Grid.rounded hR hv.1 le_rfl i) (Grid.rounded hR hv.2 le_rfl j)

end
end Tidal.Letter.Assembly
