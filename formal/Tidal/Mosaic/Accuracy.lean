import Tidal.Mosaic.Assembly
import Tidal.Regularity.Order

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Regularity

omit [Fintype ι] in
theorem near_close (hg : Solution P g) (hG : Solution P G)
    (h : Recover.Near B k E (G.record B) (g.record B)) :
    Close k B E (full G) (full g) := by
  rintro x (i|i) j hj
  · have hh := h.diagonal x
    rw [hG.rebuild,hg.rebuild] at hh
    simpa only [Weighted.one] using! (hh i).bounds j hj
  cases i
  · simpa only [Weighted.one] using! (h.height x).bounds j hj
  simpa only [Weighted.one] using! (h.potential x).bounds j hj

omit [Fintype ι] in
theorem close_at (hg : Solution P g) (hG : Solution P G) {F : Reduced.Field}
    (he : (G.record B).Germ (g.record B) x) (h : Close k B E (full g) F)
    (i : Index) {j : ℕ} (hj : j ≤ k) :
    |iteratedDeriv j (trace (full G) B i - trace F B i) x| ≤ E := by
  have hh : trace (full G) B i =ᶠ[𝓝 x] trace (full g) B i :=
    (eventually_eventually_nhds.mpr he).mono fun y hy => congrFun (agree hG hg hy) i
  rw [(hh.sub (Filter.EventuallyEq.refl (𝓝 x) (trace F B i))).iteratedDeriv_eq]
  exact h x i j hj

theorem Assembly.close (h : Assembly P B r a b g w G) (he : 0 ≤ E)
    (hw : ∀ i, Close k B E (full (w i)) (full g)) :
    Close k B E (full G) (full g) := by
  intro x i j hj
  rcases h.cases_at x with hx|⟨l,hx⟩
  · have hh : Close k B E (full g) (full g) := by
      intro y z n _
      simp [he]
    exact close_at h.base h.result hx hh i hj
  exact close_at (h.pieces l) h.result hx (hw l) i hj

omit [Fintype ι] in
theorem transport (h : Solution P g) (hp : 0 < P) (k : ℕ) (B L : ℝ) :
    ∃ C > (0:ℝ), ∀ G, Solution P G → ∀ E ≥ (0:ℝ), C*E < 1 →
      Close k B E (full G) (full g) → ∀ t, |t-B| ≤ L →
        Close k t (C*E) (full G) (full g) := by
  obtain ⟨C,hC,he⟩ := Regularity.continuous hp (sol h) k B L
  exact ⟨C,hC,fun G H => he _ (sol H)⟩

end
end Tidal.Mosaic
