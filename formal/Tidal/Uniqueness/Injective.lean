import Tidal.Optical.Terminal
import Tidal.Uniqueness.Momentum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Uniqueness
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

variable {l c : ℝ}

theorem unique (h : Optical.Travel o l) (hp : Flight o a p) (hr : Flight o a r)
    (hp' : Tendsto p atTop (𝓝 q)) (hr' : Tendsto r atTop (𝓝 q)) : p 0 = r 0 := by
  have he {y : ℝ → Plane} (hy : Flight o a y) (ht : Tendsto y atTop (𝓝 q)) :
      endpoint o a (y 0) = q := by
    apply tendsto_nhds_unique (h.arrives a _)
    exact ht.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ hu => hy.eq hu)
  exact h.injective a ((he hp hp').trans (he hr hr').symm)

theorem Light.terminal (h : Light o C) (h0 : o.a = 0) : Terminal o := by
  obtain ⟨l,hl⟩ := h.travel h0
  exact (show Optical.Travel o l from ⟨h0,hl⟩).terminal

theorem injective (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    Function.Injective (endpoint o a) := ((light_of_tail h).terminal h0).faithful a

theorem Terminal.of_square (h0 : o.a = 0) (hC : 1 ≤ C)
    (hh : ∀ᶠ t in atTop, o.R t ≤ C^2*o.n t^2) : Terminal o :=
  (light_of_square hC hh).terminal h0

theorem Terminal.of_tail (h : Tail o C) (h0 : o.a = 0) : Terminal o :=
  (light_of_tail h).terminal h0

theorem torus (h : Tail o C) (h0 : o.a = 0) {d e f g : StateAt}
    (hd : Ends o c d e) (hf : Ends o c f g) (α β : ℝ) (k : ℤ)
    (he : g = shift e α β k) : f = shift d α β k :=
  (Terminal.of_tail h h0).torus hd hf α β k he

theorem unique_limit (h : Tail o C) (h0 : o.a = 0) (c : ℝ) (d : StateAt) :
    ∃! e, Ends o c d e := (Terminal.of_tail h h0).unique_limit c d

end
end Tidal.Uniqueness
