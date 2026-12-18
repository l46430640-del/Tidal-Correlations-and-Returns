import Tidal.Assembly.Records

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

namespace Aligned

variable (h : N.Aligned w)
include h

theorem left (c : ℝ) (l : S) (x : Rider (Data.first d)) :
    (N.model c l).experiment.Left (N.west l x) := by
  obtain ⟨hf,hx,_⟩ := h.here c l x
  exact ⟨hf,hx.symm ▸ x.inside⟩

theorem right (c : ℝ) (l : S) (y : Rider (Data.second d)) (ε : ℝ) :
    (N.model c l).experiment.Right ε (N.series l y ε) := by
  obtain ⟨hf,hy,_⟩ := h.there c l ε y
  exact ⟨hf,hy.symm ▸ y.inside⟩

theorem original (c : ℝ) (m : S) (y : Rider (Data.second d)) :
    (N.model c m).experiment.Right 0 (N.east m y) := by
  have ht := h.there c m 0 y
  rw [N.rate_zero] at ht
  exact ⟨ht.1,ht.2.1.symm ▸ y.inside⟩

theorem pairing (c : ℝ) (l : S) (x : Rider (Data.first d)) (y : Rider (Data.second d)) :
    (N.model c l).Pairing w x.x y.x x.v y.v (N.west l x) (N.series l y) := by
  have a := (N.model c l).selection.law
  have hb := h.left c l x
  have hr := h.right c l y
  have hv := (h.here c l x).2
  have hw := fun ε => (h.there c l ε y).2
  have hg : 0 < max x.v.G y.v.G := x.unit.1.trans_le (le_max_left _ _)
  have hl : (N.west l x).start.G ≤ max x.v.G y.v.G := by rw [hv.2]; exact le_max_left _ _
  have hu (ε) (_ : ε ∈ N.changes l) : (N.series l y ε).start.G ≤ max x.v.G y.v.G := by
    exact (congrArg Particle.Velocity.G (hw ε).2).le.trans (le_max_right _ _)
  apply Family.Report.pairing _ h.ready (fun ε hε => (h.typical l ε hε).1)
  let p := N.model c l
  refine ⟨⟨hb,hr⟩,fun ε => (actual (p.left hb ε)).observed (p.world ε).regular hv.1 hv.2,
    fun ε he => (actual (p.right (hr ε) he)).observed (p.world ε).regular (hw ε).1 (hw ε).2,
    fun ε he _ hi _ hj => p.isolated hb (hr ε) he hi hj,
    a.statistics _ _ (hb.1.trans (hr 0).1.symm),a.quantitative _ _ hg hl hu,fun ε hε => ?_⟩
  obtain ⟨_,h₁,h₂⟩ := h.typical l ε hε
  exact ⟨fun n => (a.perturbed ε hε).schedule _ _ (h.tests n) (h₁ n),
    fun n => (a.reverse ε hε).schedule _ _ (h.tests n) (h₂ n)⟩

end Aligned
end Assembly

end
end Tidal.Letter
