import Tidal.Prism.Scalar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}


theorem prototype (hx : 1 < x) (s : Side)
    (hg : g.m = profile a i hx (ideal s a i).1) :
    amplitude (image g (1/x) (dir a i)) = 8*Ranks.Kasner (s.target (parameter x))/27 := by
  obtain ⟨_,hz,_⟩ := ideal s a i
  have ht : dir a i*s.finalTilt a i = (s.sign : ℝ) := by
    simpa [oriented] using congrArg Complex.re hz
  have hd : denom (image g (1/x) (dir a i)) = (1+gap s x)/2 := by
    change 1-1/x*dir a i*g.m.h/2 = _
    rw [mul_assoc,hg]
    change 1-1/x*(dir a i*s.finalTilt a i)/2 = _
    rw [ht,gap]
    ring
  have hh : wave (image g (1/x) (dir a i)) =
      back (g.c:ℂ) g.s (arc (major x) (1/x:ℝ) ↑(s.sign : ℝ)) := by
    rw [wave_image,hg,profile]
    simp only [hz]
  rw [amplitude,tsq,hh,(invariants g.unit hx s).1,Complex.ofReal_re,hd,← index_value hx]
  change 4*gap s x*(1+gap s x)*(1/x)^2/(16*((1+gap s x)/2)^4) = _
  have := gap_pos hx s
  field_simp
  ring

/-- The real quadratic trace gives a uniformly regular substitute for the
speciality index on both sides, including the outgoing flat limit. -/
theorem intensity_law (a : Train) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ θ x : ℝ,
      δ ≤ |sin θ| → Estimate a i x → ∀ s : Side,
      |intensity a.o (endpoint a i s) θ-8*Ranks.Kasner (s.target (parameter x))/27| ≤
        C*Panorama.tolerance a i δ := by
  obtain ⟨ε,C,hε,hC,h⟩ := amplitude_control
  refine ⟨C,hC,?_⟩
  filter_upwards [bands a,(tends a δ).eventually (gt_mem_nhds hε)]
    with i hi hs θ x hθ e s
  obtain ⟨f,ht,hu⟩ := edge hi s
  obtain ⟨g,hg,hb⟩ := locate f e (ideal s a i).1 θ
  have hv := hb.trans (add_le_add le_rfl (edges ht (s.side a i) hu hδ hθ))
  have hr : |1/x| ≤ 1 := by
    have hx := zero_lt_one.trans e.large
    rw [abs_of_pos (by positivity : 0 < 1/x)]
    exact ((div_lt_one hx).mpr e.large).le
  rw [← read_amplitude f.active,← prototype e.large s hg]
  exact (h (bounded _ hr (orient _ _)) (hv.trans hs.le)).trans
    (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hC))

end
end Tidal.Prism
