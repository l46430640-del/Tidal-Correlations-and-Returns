import Tidal.Scale.Signals
import Tidal.Scale.Failure
import Tidal.Solo.Hard

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- The same two tables of bits and lengths for all choices of launches,
triads and cuts, before choosing any restriction on the steps. -/
structure Limits (N : Assembly δ d C σ u S) : Prop where
  scans : ∀ c (l m : S) (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (a : Axes (N.west l x)) (e : Axes (N.east m y)) (j k : ℕ → Scan.Cut),
    let g := ((N.model c l).world (m.val-l)).g
    let X := a.signal g
    let Y := e.signal g
    (Scan.word X j = bits (Selection.record u l) ∧ Scan.lengths X j = digit (Selection.record u l)) ∧
    (Scan.word Y k = bits (Selection.record u m) ∧ Scan.lengths Y k = digit (Selection.record u m))
  locate : ∀ c (l m : S), l ≠ m → ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d))
    (a : Axes (N.west l x)) (e : Axes (N.east m y)) (j k : ℕ → Scan.Cut),
    let g := ((N.model c l).world (m.val-l)).g
    let r := Scan.lengths (a.signal g) j
    let s := Scan.lengths (e.signal g) k
    Scale.Local r s |m.val-l| ∧ Scale.Local s r |m.val-l|
  sharp : ∀ (l : S) H, RightFull H → ∀ ρ > 0,
    let z := Selection.record u l
    let r ε := Selection.record u (N.rate l ε)
    let U ε := bits (r ε)
    let R ε := digit (r ε)
    Scale.Sharp (N.changes l ∩ H) (bits z) (digit z) U R ρ ∧
    ∀ k, Span.frequencyAtLeast (Solo.Hard (N.changes l ∩ H) ρ U R k)
      (Scale.share [1] (by simp [Echo.Legal]))

theorem Aligned.limits (h : N.Aligned w) (ht : N.Precision) : N.Limits := by
  refine ⟨fun c l m x y a e j k => ⟨(h.west c l x _).scan a j,(h.east c l m y).scan e k⟩,?_,?_⟩
  · intro c l m he x y a e j k
    dsimp only
    rw [((h.west c l x _).scan a j).2,((h.east c l m y).scan e k).2]
    refine ⟨ht.chart.localize ht.small l.2 m.2 (Subtype.val_injective.ne he),?_⟩
    rw [abs_sub_comm]
    exact ht.chart.localize ht.small m.2 l.2 (Subtype.val_injective.ne he.symm)
  intro l H hH ρ hρ
  let p := N.model 0 l
  let x : Rider (Data.first d) := ⟨d,⟨1,0,0,0⟩,⟨le_rfl,by linarith [p.setup.arcs.short]⟩,
    by norm_num [Particle.Velocity.unit]⟩
  have hs : Scale.Supply (u 0) σ l S (N.changes l ∩ H) (Selection.record u) :=
    ⟨ht.chart,l.2,Streak.full_inter (h.full l).2.2 hH,fun ε he => by
      rw [← N.rate_mem he.1]; exact (N.rate l ε).2⟩
  have hy (ε) (he : ε ∈ N.changes l ∩ H) : Base (Selection.record u (l.val+ε)) := by
    rw [← N.rate_mem he.1]
    exact (N.model 0 (N.rate l ε)).selection.law.base
  have hu (ε) (he : ε ∈ N.changes l ∩ H) :
      bits (Selection.record u (N.rate l ε)) = bits (Selection.record u (l.val+ε)) := by
    rw [N.rate_mem he.1]
  have hr (ε) (he : ε ∈ N.changes l ∩ H) :
      digit (Selection.record u (N.rate l ε)) = digit (Selection.record u (l.val+ε)) := by
    rw [N.rate_mem he.1]
  have hb := (h.west 0 l x 0).marginal
  exact ⟨Scale.sharp hs ht.small hb p.selection.law.base hy hρ rfl rfl hu hr,
    fun k => Solo.hard hs ht.small hb hρ k hu hr⟩

end Assembly

end
end Tidal.Letter
