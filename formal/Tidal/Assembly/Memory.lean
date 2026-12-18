import Tidal.Assembly.Playback
import Tidal.Watch.Uniform

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (price freeze price_le)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ}

/-- A bounded second coefficient cannot give density-one success,
even keeping all scalar readings, even with a fixed list and tolerance,
and even when the amplitude and the exact length date are disclosed. -/
def MemoryLimit (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ (p : ℕ → ℝ) (c b : ℝ), (∀ᶠ a in atTop, p a ≤ price c b a) →
    ∀ ι : Type, Finite ι → ∀ (P : ArchiveList R p ι) (k : ℕ),
      ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ ρ > (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
        ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ N.missedList P k ⟨l,hl⟩)

theorem Aligned.memory (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u)
    (hf : Selection.Family C σ u) (ht : N.Delay) : N.MemoryLimit := by
  intro R hR p c b hp ι hι P k
  obtain ⟨s,hs'⟩ := exists_nat_gt c
  have hc : c ≤ 2*((s:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  let Q (J : ℕ) := expand (u 0) C (Data.margin d) c (b+2*log (1/Entropy.h)+1) J P
  have hv (J : ℕ) := ht.shortlist hm hR (Q J) hc k
  filter_upwards [ae_restrict_mem hm,(Watch.restrict hf.fiber hs hm).pull
    (freeze hR (u 0) C hd),ae_all_iff.mpr hv] with l hl hx hh
  obtain ⟨J,hJ⟩ := hx p (by
    filter_upwards [hp,price_le c b] with n hh ht using hh.trans ht)
  obtain ⟨t,h₁,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.playback (l := ⟨l,hl⟩) hR hJ hp P k)
  refine ⟨hl,_,Cluster.loss_pos s (span (Variants R p J ι) k),?_⟩
  apply ((hh J).and_eventually ((eventually_lt_nhds h₁).filter_mono nhdsWithin_le_nhds)).mono
  rintro r ⟨hr,h₃⟩
  exact hr.trans (measure_mono fun ε he => ⟨he.1,h₂ ⟨he.1.1,he.1.2.trans h₃⟩ he.2⟩)

end
end Tidal.Letter.Assembly
