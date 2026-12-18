import Tidal.Assembly.Upper
import Tidal.Budget.Fixed
import Tidal.Cluster.Window

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover
open Cluster (budget)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S}

/-- Each extra era of warning costs two units of log log m. The
allowance for a given loss bound does not grow with the warning. -/
def Tariff (N : Assembly δ d C σ u S) (cost : ℝ) (risk : ℕ → ℝ) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ B, ∀ η > 0, ∀ α > 0, ∀ k w : ℕ, 0 < w → ∀ b : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      volume (Ioo 0 r ∩ {ε | ε ∈ N.changes a ∧ N.Splits a ε ∧
        N.Advance a B η ε (budget (2*(w:ℝ)+2*k+cost) b ε) 1 w}ᶜ) ≤
        ENNReal.ofReal ((risk k+α)*r)

def Marginal (N : Assembly δ d C σ u S) := N.Tariff 20 (fun k => 19*(13/20)^k)

def Refined (N : Assembly δ d C σ u S) := N.Tariff 22 (fun k => 19/2*Spelling.peak k)

theorem Upper.marginal (h : N.Upper) : N.Marginal := by
  filter_upwards [h] with l hl
  obtain ⟨he,hp⟩ := hl
  refine ⟨he,fun B η hη α hα k w hw b => ?_⟩
  have hi := m_top.eventually (Budget.fixed_cost (show 1 ≤ w+(k+2) by omega) b)
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  filter_upwards [hp B η hη α hα,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr hd
  apply le_trans _ (hr k)
  apply measure_mono
  rintro ε ⟨hε,ha⟩
  refine ⟨hε,fun hg => ha ⟨hg.1,hg.2.1,?_⟩⟩
  obtain ⟨hc,hM⟩ := hh (show ε ∈ Ioo (0:ℝ) t from ⟨hε.1,hε.2.trans hd⟩)
  have heq : 2*(w:ℝ)+2*k+20 = 2*((w+(k+2):ℕ):ℝ)+16 := by push_cast; ring
  rw [heq]
  exact hg.2.2 1 w one_pos hw hc _ hM

end
end Tidal.Letter.Assembly
