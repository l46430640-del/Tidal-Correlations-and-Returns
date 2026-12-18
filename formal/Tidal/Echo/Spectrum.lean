import Tidal.Echo.Oscillation
import Tidal.Echo.Dense
import Tidal.Subsequence.Frequencies

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

open Crossover (fraction count Base)
variable {E : Set ℝ} {f : ℝ → ℝ}

theorem lag : ∀ᵐ x ∂phase, Tendsto (fraction x (gaussMap x)) atTop (𝓝 (Subsequence.freq 0)) := by
  filter_upwards [volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
    (Subsequence.frequency 0)] with x hx
  refine hx.congr fun n => ?_
  simp [fraction,count,Deviation.diagSum,Deviation.mismatch,Deviation.moves,
    Subsequence.visits,Subsequence.crest,Function.iterate_succ_apply,← Function.iterate_succ_apply']
  exact congrArg (· / (n:ℝ)) (Finset.sum_boole
    (fun i => bit (gaussMap^[i] x) ≠ bit (gaussMap^[i] (gaussMap x))) _).symm

theorem fixed (x : ℝ) : Tendsto (fraction x x) atTop (𝓝 0) := by
  have he : fraction x x = fun _ => 0 := by
    ext
    simp [fraction,count,Deviation.diagSum,Deviation.mismatch,Deviation.moves]
  exact he.symm ▸ tendsto_const_nhds

def Spectrum (x y : ℝ) :=
  (∀ k : ℕ, MapClusterPt 0 atTop (fraction (gaussMap^[k] x) y)) ∧
  ∀ a ∈ Icc (0:ℝ) (Subsequence.freq 0), MapClusterPt a atTop (fraction x y)

theorem spectrum {K : ℝ} (h : Fiber E f K) (hf : Measurable f) (ht : Thick E)
    (hc : ContinuousOn f E) (hb : ∀ y ∈ E, Base (f y)) :
    ∀ᵐ x ∂volume.restrict E, ∀ᶠ y : E in residual E, Spectrum (f x) (f y) := by
  filter_upwards [dense h hf ht,h.pull lag] with x hx hl
  have hi : ∀ᶠ y : E in residual E, ∀ k : ℕ,
      MapClusterPt 0 atTop (fraction (gaussMap^[k] (f x)) (f y)) := by
    refine eventually_countable_forall.mpr fun k => oscillation (local_count hc hb _)
      ((hx k).mono fun y hy => ?_)
    exact Joins.limit hy (fixed _)
  have hu : ∀ᶠ y : E in residual E,
      MapClusterPt (Subsequence.freq 0) atTop (fraction (f x) (f y)) :=
    oscillation (local_count hc hb _) ((hx 1).mono fun _ hy => Joins.limit hy hl)
  filter_upwards [hi,hu] with y he hg
  exact ⟨he,fun _ ha => fill (he 0) hg ha ha.1⟩

structure Alternatives (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  edit : Freedom E f x
  product : ∀ᵐ y ∂volume.restrict E, Letter.PairData (f x) (f y)
  oscillates : ∃ T : Set E, IsGδ T ∧ Dense T ∧ ∀ y ∈ T, Spectrum (f x) (f y)

theorem alternatives {K : ℝ} (h₁ : Fiber E f K) (hm : Measurable f) (hc : IsCompact E)
    (ht : Thick E) (h₂ : ContinuousOn f E) (hb : ∀ x ∈ E, Base (f x)) :
    ∀ᵐ x ∂volume.restrict E, Alternatives E f x := by
  let : CompactSpace E := isCompact_iff_compactSpace.mp hc
  filter_upwards [freedom h₁ hm,h₁.pull (Measure.ae_ae_of_ae_prod Letter.pairs),
    spectrum h₁ hm ht h₂ hb] with x he hp ho
  obtain ⟨T,hT,hg,hd⟩ := mem_residual.mp ho
  exact ⟨he,h₁.pull hp,T,hg,hd,fun _ hy => hT hy⟩

end
end Tidal.Echo
