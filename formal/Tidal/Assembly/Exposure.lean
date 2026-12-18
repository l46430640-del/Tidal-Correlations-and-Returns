import Tidal.Sensor.Decision
import Tidal.Sensor.Relaxation
import Tidal.Assembly.Prediction

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
open Tides Sensor

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ} {w : ℕ → ℕ → ℝ}
    {A : Assembly δ d C σ u S} {μ : ℝ} {f B : ℝ → ℝ}

namespace Aligned

variable (h : A.Aligned w)
include h

/-- The sharp cap law holds on either arm, at every prescribed bit. -/
theorem exposed (l : S) (i : ℕ) :
    Exposed (A.west l) i (π/2) ∧ Exposed (A.east l) i (3*π/2) := by
  let p := A.model 0 l
  have ha := p.experiment.base.1
  have hd := h.wide
  have h₁ : ∀ x, |π/2-x| ≤ 1/4 → x ∈ Data.first d := by
    intro x hx
    constructor <;> linarith only [hd,(abs_le.mp hx).1,(abs_le.mp hx).2,pi_gt_three]
  have h₂ : ∀ x, |3*π/2-x| ≤ 1/4 → x ∈ Data.second d := by
    intro x hx
    constructor <;> linarith only [hd,(abs_le.mp hx).1,(abs_le.mp hx).2,pi_gt_three]
  refine ⟨Sensor.exposed p.setup p.selection.base ha _ (h.here 0 l)
    (.inl (h₁ _ (by simp))) h₁ i,Sensor.exposed p.setup p.selection.base ha _
    (fun y => ?_) (.inr (h₂ _ (by simp))) h₂ i⟩
  have hy := h.there 0 l 0 y
  rw [A.rate_zero] at hy
  exact hy

/-- Prescribe both reported indices in an ordinary experiment.
Only the launches and the reports change. -/
theorem targets (c : ℝ) (l : S) {ε : ℝ} (he : ε ∈ A.changes l)
    (i : ℕ) (z z' : ℂ) (hμ : 0 < μ) (hf : Subquadratic f) (hB : ∀ t, 0 < B t) :
    ∃ (x : Rider (Data.first d)) (y : Rider (Data.second d)) (M N : Mat),
      let b := A.west l x
      let r := A.series l y
      (A.model c l).Pairing w x.x y.x x.v y.v b r ∧
      Actual ((A.model c l).world ε).g b ∧ Actual ((A.model c l).world ε).g (r ε) ∧
      Report M b i z μ f B ∧ Report N (r ε) i z' μ f B := by
  obtain ⟨x,M,hm⟩ := (h.exposed l i).1.report
    (fun x => (h.here c l x).2.2) hμ z hf hB
  obtain ⟨y,N,hn⟩ := (h.exposed (A.rate l ε) i).2.report
    (fun y => (h.there c l ε y).2.2) hμ z' hf hB
  have hp := h.pairing c l x y
  exact ⟨x,y,M,N,hp,(hp.here ε).toActual,(hp.there ε (.inr he)).toActual,hm,hn⟩

/-- The right observer and exact right input can even be specified
in advance. Neither of the two first differences can then be certified
by iterating the two reports. -/
theorem same_input (c : ℝ) (l : S) (y : Rider (Data.second d))
    {ε : ℝ} (he : ε ∈ A.changes l) (i : ℕ)
    (hμ : 0 < μ) (hf : Subquadratic f) (hB : ∀ t, 0 < B t) :
    let p := A.model c l
    let g := (p.world ε).g
    let r := A.series l y ε
    let M := (Axes.standard r).weyl g (r.beat i)
    let P := Dial.q M-1
    ∃ (x : Rider (Data.first d)) (N : Mat),
      let b := A.west l x
      p.Pairing w x.x y.x x.v y.v b (A.series l y) ∧
      Report N b i (special M) μ f B ∧ Dial.q N = Dial.q M ∧
      p.Images 2 (max x.v.G y.v.G) ε i P P ∧
      (∀ ρ ≥ 0, ¬Predicts (Selection.record u l) (phases u l (A.changes l) ε) i P P ρ) ∧
      ∀ ρ j, ¬Alert.Found Prod.fst P P ρ j ∧ ¬Alert.Found Prod.snd P P ρ j := by
  intro p g r M P
  have ha : Actual g r := actual (p.right (h.right c l y ε) (.inr he))
  have hm : (special M).im = 0 ∧ 1 < (special M).re :=
    (ha.encounters (Axes.standard r) (r.beat_in i)).1.mpr ⟨i,rfl⟩
  have hn : special M ≠ 0 := fun hz => (zero_lt_one.trans hm.2).ne' (congrArg Complex.re hz)
  obtain ⟨x,N,ht,hN,heq,hh⟩ := (h.exposed l i).1.report
    (fun x => (h.here c l x).2.2) hμ (special M) hf
    (B := fun t => min (B t) 1) (fun t => lt_min (hB t) one_pos)
  have hq : Dial.q N = Dial.q M := by
    rw [same_shape N (heq.symm ▸ hn),heq,← same_shape M hn]
  let b := A.west l x
  have hp := h.pairing c l x y
  refine ⟨x,N,hp,⟨ht,hN,heq,?_⟩,hq,?_,?_,fun _ _ =>
    ⟨fun h => h.2.2.1 rfl,fun h => h.2.2.1 rfl⟩⟩
  · intro g H
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh H
    exact ⟨h₁,(le_min_iff.mp h₂).1,(le_min_iff.mp h₃).1,h₄⟩
  · have h₁ : Fits 2 b g i N := by
      refine ⟨_,b.stamp_in .late i,Axes.standard b,?_⟩
      rw [sub_self,zero_mul,exp_zero]
      exact (le_min_iff.mp (hh (hp.here ε).toActual).2.1).2
    have h₂ : Fits 2 r g i M := by
      refine ⟨_,r.stamp_in .late i,Axes.standard r,?_⟩
      change Optics.weight (M-M) ≤ _
      simp [Optics.weight,Optics.power]
    have hl : b.start.G ≤ max x.v.G y.v.G := by
      rw [(hp.here ε).initial]; exact le_max_left ..
    have hr : r.start.G ≤ max x.v.G y.v.G := by
      rw [(hp.there ε (.inr he)).initial]; exact le_max_right ..
    have hi := hp.images (h₁.weighted hl) (h₂.weighted hr)
    rwa [hq] at hi
  intro ρ hρ hh
  have h₀ : |P-P| ≤ ρ := by simpa using hρ
  obtain ⟨_,hj,_⟩ := hh P P h₀ h₀
  exact hj.1 rfl

end Aligned
end Tidal.Letter.Assembly
