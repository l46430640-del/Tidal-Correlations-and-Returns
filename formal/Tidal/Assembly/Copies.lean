import Tidal.Assembly.Pairing
import Tidal.Echo.Station

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

namespace Assembly.Aligned

variable (h : N.Aligned w)
include h

theorem west (c : ℝ) (l : S) (x : Rider (Data.first d)) (ε : ℝ) :
    Echo.Station ((N.model c l).world ε).g (N.west l x) x.x x.v d := by
  let y : Rider (Data.second d) := ⟨π+d,x.v,⟨le_rfl,by
    linarith [(N.model c l).setup.arcs.short]⟩,x.unit⟩
  have z := h.pairing c l x y
  exact ⟨(z.here ε).toActual,
    (z.sites 0 (.inl rfl)).1.1,
    (z.here ε).position,(z.here ε).initial,z.statistics.localLaw,z.here_all ε⟩

theorem east (c : ℝ) (l m : S) (y : Rider (Data.second d)) :
    Echo.Station ((N.model c l).world (m.val-l)).g (N.east m y) y.x y.v d := by
  let x : Rider (Data.first d) := ⟨d,y.v,⟨le_rfl,by
    linarith [(N.model c m).setup.arcs.short]⟩,y.unit⟩
  have z := h.pairing c m x y
  have hq := h.original c m y
  have ha := actual (Echo.transplant (N.model c l) hq)
  have law := (N.model c m).selection.law
  obtain ⟨_,_,h₀⟩ := law.exists
  obtain ⟨_,hS,hm,_⟩ := law.control
  have hs : Sensor.Clear (Data.margin d) (N.east (N.rate m 0) y) :=
    (z.sites 0 (.inl rfl)).2.1
  have hu : Marginal (N.east (N.rate m 0) y) := z.statistics.original.localLaw
  have ht := h.there c m 0 y
  rw [N.rate_zero] at hs hu ht
  exact ⟨ha,hs,ht.2.1,ht.2.2,hu,
    ha.readings ((N.model c m).experiment.right_warnings h.ready hq) h₀.left hS hm⟩

end Assembly.Aligned

namespace Assembly

/-- Both entire Weyl histories in the mixed solution are unchanged from
separate, unmixed solutions. The proper time origins agree at launch. -/
structure Copies (N : Assembly δ d C σ u S) (c : ℝ) (l m : S)
    (x : Rider (Data.first d)) (y : Rider (Data.second d)) : Prop where
  local_rates : let g := ((N.model c l).world (m.val-l)).g
    Symmetry.expansion g (u 0) x.x = exp l / Data.ell u ∧
    Symmetry.expansion g (u 0) y.x = exp m / Data.ell u
  apart : Echo.ApartOn (N.model c l) (m.val-l) (N.west l x) (N.east m y)
  first : Echo.Station ((N.model c l).world (m.val-l)).g (N.west l x) x.x x.v d
  second : Echo.Station ((N.model c l).world (m.val-l)).g (N.east m y) y.x y.v d
  identical : ∀ (a : ℝ) (f : Axes (N.west l x)) (t : Axes (N.east m y)),
    let g := ((N.model c l).world (m.val-l)).g
    EqOn (f.weyl g) (f.weyl ((N.model a l).world 0).g) (N.west l x).life ∧
    EqOn (t.weyl g) (t.weyl ((N.model a m).world 0).g) (N.east m y).life

theorem Aligned.copies (h : N.Aligned w) (c : ℝ) (l m : S)
    (x : Rider (Data.first d)) (y : Rider (Data.second d)) :
    N.Copies c l m x y := by
  have hL := h.west c l x (m.val-l)
  have hR := h.east c l m y
  refine ⟨?_,Echo.separate (h.left c l x) (h.original c m y),hL,hR,fun a f t => ?_⟩
  · have ha := (N.model c l).setup.arcs
    have ht : -Data.margin d < sin x.x := by linarith [ha.upper x.inside,ha.buffer]
    have hu : sin y.x < -2*Data.margin d := by linarith [ha.lower y.inside,ha.buffer]
    have hx : Data.bump (Data.margin d) x.x = 0 := (Data.off ha.buffer ht).eq_of_nhds
    have hy : Data.bump (Data.margin d) y.x = 1 := (Data.on_plateau ha.buffer hu).eq_of_nhds
    simp [Symmetry.area_rate,Data.area_rate,Data.density,hx,hy]
  have he := h.east a m m y
  rw [sub_self] at he
  exact ⟨hL.toActual.matrices (h.west a l x 0).toActual f,
    hR.toActual.matrices he.toActual t⟩

end Assembly

end
end Tidal.Letter
