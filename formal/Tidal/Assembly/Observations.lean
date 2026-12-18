import Tidal.Assembly.Spectrum
import Tidal.Assembly.Forecast
import Tidal.Scan.Realignment

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

def Ordinary (N : Assembly δ d C σ u S) (w : ℕ → ℕ → ℝ) :=
  ∀ c l (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    let p := N.model c l
    let b := N.west l x
    let r := N.series l y
    p.Pairing w x.x y.x x.v y.v b r ∧
    ∀ (a : ℝ → Axes b) (e : ∀ ε, Axes (r ε)) (j k : ℝ → ℕ → Scan.Cut),
      let X ε := Scan.word ((a ε).signal (p.world ε).g) (j ε)
      let Y ε := Scan.word ((e ε).signal (p.world ε).g) (k ε)
      Scan.Test (N.changes l) X Y ∧ Scan.EditLaw (N.changes l) X Y

theorem Aligned.ordinary (h : N.Aligned w) : N.Ordinary w := by
  intro c l x y
  have z := h.pairing c l x y
  exact ⟨z,fun a e j k => ⟨(z.scans a e j k).1,z.edits a e j k⟩⟩

/-- The bounds on the first joint report are common to all launches
under the weighted error bound. The error series are independent. -/
def Alarms (N : Assembly δ d C σ u S) :=
  ∀ l (B : ℝ), ∀ η > 0, ∀ β ∈ Ioo (0:ℝ) h, ∃ K > 0, ∃ J, ∀ L ≥ J,
    ∀ᶠ ε in 𝓝[N.changes l] 0, ∀ c, ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
    let g := ((N.model c l).world ε).g
    let e := N.west l x
    let s := N.series l y ε
    (∃ p q, Alert.Series η B β g e L p ∧ Alert.Series η B β g s L q) ∧
    ∀ p q, Alert.Series η B β g e L p → Alert.Series η B β g s L q →
      ∃ a j n t, Alert.Combined (Selection.record u l) (m ε) β K L n t a j p q ∧
        (let i := max a j
         |2*log (e.continuants i).1-log |p i-q i|-m ε| ≤ K) ∧
        ∀ (f : Axes e) (v : Axes s) (i k : ℕ → Scan.Cut),
          First (fun r => Scan.word (f.signal g) i r ≠ Scan.word (v.signal g) k r) n ∧
          First (fun r => Scan.lengths (f.signal g) i r ≠ Scan.lengths (v.signal g) k r) t

theorem Aligned.alarms (h : N.Aligned w) : N.Alarms := by
  intro l B η hη β hb
  obtain ⟨K,hK,J,hJ⟩ := (N.forecast l B hη).unknown β hb
  obtain ⟨_,hr,hx,_⟩ := (N.model 0 l).selection.law.controls
  refine ⟨K,hK,J,fun L hL => ?_⟩
  filter_upwards [self_mem_nhdsWithin,hJ L hL] with ε he ht c x y
  let g := ((N.model c l).world ε).g
  let e := N.west l x
  let s := N.series l y ε
  obtain ⟨p,hp⟩ := Alert.available η B β g e L
  obtain ⟨q,hq⟩ := Alert.available η B β g s L
  have z := h.pairing c l x y
  obtain ⟨hs,hv⟩ := z.sites ε (.inr he)
  refine ⟨⟨p,q,hp,hq⟩,fun p q hp hq => ?_⟩
  obtain ⟨a,j,ha,hc,hf⟩ := ht.measured (hr.point _ hx) g e s hs hv p q hp hq
  exact ⟨a,j,_,_,ha,hc,fun f v => hf f v (z.here_all ε f) (z.there_all ε (.inr he) v)⟩

end Assembly

end
end Tidal.Letter
