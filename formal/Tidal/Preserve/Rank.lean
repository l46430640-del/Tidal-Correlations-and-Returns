import Tidal.Geometry.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Preserve
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity
open scoped ContDiff Classical
variable {s : Model} {p : Point} {K : Set Point} {Y : ℕ → World}
  {hY : ∀ n, Solution s.P (Y n)}

variable {α : Type*} {l : Filter α} {F G : α → Scalar} {f g : Scalar}

abbrev Differential := Point →L[ℝ] ℝ

theorem components (L : Differential) :
    L (1,0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      L (0,1) • ContinuousLinearMap.snd ℝ ℝ ℝ = L := by
  ext <;> simp

theorem differential (h : SmoothLimit l F f) (p : Point) :
    Tendsto (fun z : α × Point => fderiv ℝ (F z.1) z.2) (l ×ˢ 𝓝 p) (𝓝 (fderiv ℝ f p)) := by
  have hd (v : Point) : Tendsto (fun z : α × Point => fderiv ℝ (F z.1) z.2 v)
      (l ×ˢ 𝓝 p) (𝓝 (fderiv ℝ f p v)) := h.near [v] p
  have hh := ((hd (1,0)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    ((hd (0,1)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  simpa only [components] using hh

def independent (f g : Scalar) (p : Point) :=
  LinearIndependent ℝ ![fderiv ℝ f p,fderiv ℝ g p]

theorem rank (h : SmoothLimit l F f) (k : SmoothLimit l G g) (hc : IsCompact K)
    (hi : ∀ p ∈ K, independent f g p) :
    ∀ᶠ n in l, ∀ p ∈ K, independent (F n) (G n) p := by
  apply preserve (φ := fun n p => ![fderiv ℝ (F n) p,fderiv ℝ (G n) p])
    (ψ := fun p => ![fderiv ℝ f p,fderiv ℝ g p])
    (S := {v : Fin 2 → Differential | LinearIndependent ℝ v}) hc _ (fun p hp => (hi p hp).eventually)
  intro p _
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact differential h p
  exact differential k p

end
end Tidal.Preserve
