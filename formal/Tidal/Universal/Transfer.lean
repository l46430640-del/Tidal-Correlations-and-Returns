import Tidal.Universal.Profiles

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

theorem Near.accurate {u : ℝ} (h : Near S₀ f₀ S f (ε/2) x) (hx : x ∉ S)
    (hd : d ≤ ε/2) (he : |u-f₀ x| < d) : |u-f x| < ε := by
  linarith only [h.value hx,hd,he,abs_sub_le u (f₀ x) (f x)]

theorem Near.standing (h : Near S₀ f₀ S f (ε/2) x) (hd : d ≤ ε/2)
    (ha : Standing s W J S₀ f₀ d x) : Standing s W J S f ε x := by
  refine ⟨fun hx => ha.1 (h.same.mpr hx),fun hx => ?_⟩
  filter_upwards [ha.2 (h.same.not.mpr hx)] with y hy
  exact ⟨hy.1,h.accurate hx hd hy.2⟩

theorem Near.moving (h : Near S₀ f₀ S f (ε/2) x) (hd : d ≤ ε/2)
    (ha : Moving s W S₀ f₀ d x μ q) : Moving s W S f ε x μ q := by
  refine ⟨fun hx => ha.1 (h.same.mpr hx),fun hx => ?_⟩
  obtain ⟨hc,he⟩ := ha.2 (h.same.not.mpr hx)
  exact ⟨hc,h.accurate hx hd he⟩

/-- The exceptional label set is measured once for all the momenta in a box. -/
def Bounded (s : Model) (L D : ℝ) :=
  ∀ μ, ‖μ‖ ≤ L → Voyage.Density s.P L D (label s μ)

theorem combine {ι : Type} [MeasureSpace ι] {U V W : Set ι}
    (h : U ⊆ V ∪ W) (hε : 0 < ε) (hd : d ≤ ε/2)
    (hV : volume V ≤ ENNReal.ofReal d) (hW : volume W ≤ ENNReal.ofReal (ε/2)) :
    volume U ≤ ENNReal.ofReal ε := by
  refine (measure_mono h).trans ((measure_union_le _ _).trans
    ((add_le_add (hV.trans (ENNReal.ofReal_le_ofReal hd)) hW).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

theorem transfer (h : Step r s W J S₀ f₀ n B d) (hL : L ≤ B) (hk : k ≤ n)
    (hε : 0 < ε) (hd : d ≤ ε/2) (hb : Bounded r L D)
    (hv : volume (Ico 0 r.P \ K) ≤ ENNReal.ofReal (ε/2))
    (hv' : volume (Ico 0 r.P \ K) * ENNReal.ofReal (2*D) ≤ ENNReal.ofReal (ε/2))
    (ha : ∀ x ∈ K, Near S₀ f₀ S f (ε/2) x) : Step r s W J S f k L ε := by
  refine ⟨h.arcs,h.inside,h.physics,h.measured,(h.close.lower hk).relax
    (hd.trans (half_le_self hε.le)),combine ?_ hε hd h.normals hv,fun μ hμ => ?_⟩
  · intro x hx
    by_cases hc : x ∈ K
    · exact .inl ⟨hx.1,fun he => hx.2 ((ha x hc).standing hd he)⟩
    exact .inr ⟨hx.1,hc⟩
  apply combine _ hε hd (h.launches μ (hμ.trans hL)) ((hb μ hμ _).trans hv')
  intro p hp
  by_cases hc : label r μ p ∈ K
  · exact .inl ⟨⟨hp.1.1,hp.1.2.trans hL⟩,fun he => hp.2 ((ha _ hc).moving hd he)⟩
  exact .inr ⟨hp.1,(Voyage.represented r.period _).1,hc⟩

end
end Tidal.Universal
