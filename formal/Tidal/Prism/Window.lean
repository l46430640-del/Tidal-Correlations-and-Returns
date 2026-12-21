import Tidal.Prism.Strength

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

theorem index_estimate (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {a : Train} {i : ℕ} {θ x δ : ℝ} (s : Side),
      Band a i → Estimate a i x → 0 < δ → δ ≤ |sin θ| →
      d ≤ gap s x → Panorama.tolerance a i δ ≤ ε →
      let t := endpoint a i s
      2*d ≤ (tsq (point a.o t θ)).re ∧
      ‖special (observation a.o t θ)-↑(Ranks.Kasner (s.target (parameter x)))‖ ≤
        C*Panorama.tolerance a i δ := by
  obtain ⟨ε,C,hε,hC,h⟩ := stability hd
  refine ⟨ε,C,hε,hC,fun {a i θ x δ} s hi e hδ hs hd' he => ?_⟩
  obtain ⟨f,ht,hu⟩ := edge hi s
  obtain ⟨hb,hz,_⟩ := ideal s a i
  obtain ⟨g,hg,hb'⟩ := locate f e hb θ
  have hv := hb'.trans (add_le_add le_rfl (edges ht (s.side a i) hu hδ hs))
  have hr : |1/x| ≤ 1 := by
    have hx := zero_lt_one.trans e.large
    rw [abs_of_pos (by positivity : 0 < 1/x)]
    exact ((div_lt_one hx).mpr e.large).le
  have hh : wave (image g (1/x) (dir a i)) =
      back (g.c:ℂ) g.s (arc (major x) (1/x:ℝ) ↑(s.sign : ℝ)) := by
    rw [wave_image,hg,profile]
    simp only [hz]
  have hl : 4*d ≤ (tsq (image g (1/x) (dir a i))).re := by
    rw [tsq,hh,(invariants g.unit e.large s).1,Complex.ofReal_re]
    change 4*d ≤ 4*gap s x*(1+gap s x)
    linarith only [hd',sq_nonneg (gap s x)]
  obtain ⟨hq,hr'⟩ := h (bounded _ hr (orient _ _)) hl (hv.trans he)
  rw [hh,zero_model e.large s g.unit,read_wave f.active,
    units (Complex.ofReal_ne_zero.mpr (factor_pos f.active _).ne')] at hr'
  exact ⟨hq,hr'.trans (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hC))⟩

def Readings (I : ℂ) (R : ℝ) (x ε η : ℝ) (s : Side) :=
  ‖I-↑(Ranks.Kasner (s.target (parameter x)))‖ ≤ ε ∧ 0 ≤ R ∧ R ≤ η

/-- Uniform even for unbounded parameters. Only the outgoing side
requires a lower bound on the distance to the flat endpoint q = 1. -/
theorem readings (a : Train) (hδ : 0 < δ) (hd : 0 < d) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ᶠ i in atTop, ∀ θ x : ℝ,
      δ ≤ |sin θ| → Estimate a i x → ∀ s : Side, d ≤ gap s x →
      let M := observation a.o (endpoint a i s) θ
      Readings (special M) (Optics.balance M) x (C*Panorama.tolerance a i δ)
        (D*Panorama.tolerance a i δ^2) s := by
  obtain ⟨ε,C,hε,hC,h⟩ := index_estimate hd
  obtain ⟨D,hD,hw⟩ := windows a hδ
  have hp := zero_lt_one.trans_le hD
  refine ⟨C,9*D^2/(2*d),hC,by positivity,?_⟩
  filter_upwards [bands a,hw,(tends a δ).eventually (gt_mem_nhds hε)]
    with i hi hv hs θ x hθ e s hg
  obtain ⟨hl,hh⟩ := h s hi e hδ hθ hg hs.le
  have hb := strength (edge hi s).1.active hd hl (magnetic_bound s (hv θ x hθ e s))
  rw [show 9*(D*Panorama.tolerance a i δ)^2/(2*d) =
    9*D^2/(2*d)*Panorama.tolerance a i δ^2 by ring] at hb
  exact ⟨hh,hb⟩

end
end Tidal.Prism
