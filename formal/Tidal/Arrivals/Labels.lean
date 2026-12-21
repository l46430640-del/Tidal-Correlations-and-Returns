import Tidal.Arrivals.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

def sample (s : Model) (μ : Plane) (n : ℕ) (q : Plane) := FreeFall.phase s μ q (s.A+n)

theorem budget (s : Model) (μ : Plane) (n : ℕ) (U : Set Plane) :
    volume (sample s μ n ⁻¹' U) ≤ volume U := by
  have hm : 0 < (Reduced.charge s.K μ).twist := s.positive
  have hl := (Pilot.model s.solution s.period hm).lift
    (show s.A ≤ s.A+n from le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact ((Pilot.translation (Marked.measurable s.initial μ)).measure_preimage_le
    (_ ⁻¹' U)).trans (hl.2 U)

theorem null (s : Model) (μ : Plane) (hs : volume S = 0) :
    ∀ᵐ q ∂volume, ∀ x, Tendsto (track s μ q) atTop (𝓝 x) →
      (∃ B, ∀ᶠ t in atTop, |FreeFall.phase s μ q t 1| ≤ B) → x ∉ S := by
  have ht : Tendsto (fun n : ℕ => s.A+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [avoids (budget s μ) hs] with q hq x hx hh
  obtain ⟨B,hB⟩ := hh
  exact hq x (hx.comp ht) ⟨B,ht.eventually hB⟩

end
end Tidal.Arrivals
