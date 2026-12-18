import Tidal.Fresh.Local

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

variable {D E : Set ℝ} {f : ℝ → ℝ}

def Sections (D : Set ℝ) (x : ℝ) (Y : ℝ → ℝ) :=
  ∀ j, ∃ η > 0, ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0,
    let k := splitAt x (Y ε)+3
    ∀ u : Trial, span B k ≤ u.N → u.p = shifted x (Y ε) k → u.holes ≤ η*u.N → Fair j u

/-- For joint tests the first string is no longer arbitrary. It suffices
that the bad sections along it tend to zero. -/
theorem sections (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∀ᵐ l ∂volume.restrict E, ∀ D, MeasurableSet D → RightFull D →
      D ⊆ Streak.steps E l → ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧
        Sections U (f l) (fun ε => f (l+ε)) := by
  obtain ⟨K,hK⟩ := Resolution.fiber h he hf
  obtain ⟨W,hw⟩ := Crossover.schedule
  filter_upwards [ae_restrict_mem he,hK.pull hw.slices] with l hl hs D hm hd ht
  let V := fun n => slice W (n+3) (f l)
  have hv (n : ℕ) : MeasurableSet (V n) := measurable_prodMk_left (hw.meas _)
  have ho (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, phase (V n) ≤ ENNReal.ofReal d := by
    have hh := (tendsto_pow_atTop (by decide : 14 ≠ 0)).comp size_top
    filter_upwards [(tendsto_add_atTop_nat 3).eventually hs,
      (tendsto_add_atTop_nat 3).eventually ((hh.const_div_atTop 1).eventually_le_const hd)]
      with k hk hp
    exact hk.trans (ENNReal.ofReal_le_ofReal hp)
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := transfer h he hf hl hm hd hv ho
  refine ⟨U,hU,h₁,h₂,fun j => ?_⟩
  obtain ⟨η,hη,B,hB,hb⟩ := hw.tests j
  have hd' := hU.trans ht
  have hn := next_top (D := U) h hl (fun _ hε => (hd' hε).1) (fun _ hε => (hd' hε).2)
  refine ⟨η,hη,B,hB,?_⟩
  filter_upwards [((tendsto_add_atTop_nat 3).comp hn).eventually hb,
    self_mem_nhdsWithin] with ε hv hε
  exact not_exceptional (fun h => h₃ ε hε (hd' hε).2 (hv h))

end
end Tidal.Fresh
