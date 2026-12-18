import Tidal.Assembly.Universal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (price Detector)
open Spelling (peak)

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

def Strikes (N : Assembly δ d C σ u S) (B η : ℝ) (w : ℕ) (P : Detector)
    (Z : ℕ → ℝ) (l : S) (ε : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    Bell.Rings (u 0) C (Data.margin d) B η (Selection.record u l)
      (Selection.record u (N.rate l ε)) w P Z

/-- Use the round number in place of the amplitude. One reading per
arm suffices, independently of the previous measurements. -/
def Autonomous (N : Assembly δ d C σ u S) :=
  ∀ w k : ℕ, 0 < k → ∀ c : ℝ, 2*((w:ℝ)+k) < c → ∀ b B : ℝ, ∀ η > 0, ∃ J,
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∀ α > 6/5*peak k,
      ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩
        {ε | N.Strikes B η w (Bell.watch w J (price c b)) (price c b) ⟨l,hl⟩ ε}ᶜ)
          ≤ ENNReal.ofReal (α*r)

theorem Universal.autonomous (h : N.Universal) : N.Autonomous := by
  intro w k hk c hcost b B η hη
  obtain ⟨J,hJ,hu,_⟩ := h B η hη
  refine ⟨J,?_⟩
  filter_upwards [hu w k hk c hcost b] with l hl
  obtain ⟨hl,hv⟩ := hl
  refine ⟨hl,fun α hα => ?_⟩
  filter_upwards [hv α hα] with r hr
  refine (measure_mono ?_).trans hr
  rintro ε ⟨hi,hb⟩
  exact ⟨hi,fun he => hb ⟨he.1,he.2.1,he.2.2.rings hJ⟩⟩

end
end Tidal.Letter.Assembly
