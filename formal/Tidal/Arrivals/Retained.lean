import Tidal.Arrivals.Tail
import Tidal.Arrivals.Labels

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

open Replica

theorem represents (hg : Reduced.Radial o κ c θ P G) :
    Represents ⟨o,κ,θ,0,c⟩ G :=
  ⟨P,G,hg,by simp [Insertion.act]⟩

theorem normals (s : Model) (hr : Prescription.Regular P a G) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, Mosaic.Tail G s.g (fun _ => y) → Records.Returns s y := by
  obtain ⟨o,κ,c,θ,C,hg,hs,_⟩ := hr
  have hh : ∀ᵐ x ∂volume, x ∈ Prescription.good κ θ := ae_iff.mpr (Prescription.poles ..)
  filter_upwards [hh] with x hx
  filter_upwards [(Prescription.open_good κ θ).mem_nhds hx] with y hy ht
  exact Records.normal (r := ⟨o,κ,θ,0,c⟩) hs hy
    ((represents hg).tail (s := s) (a := fun _ => y) ht)

theorem geodesics (s : Model) (hr : Prescription.Regular P a G) (μ : Plane) :
    ∀ᵐ q ∂volume, Mosaic.Tail G s.g (track s μ q) → Oscillates s μ q := by
  obtain ⟨o,κ,c,θ,C,hg,hs,_⟩ := hr
  filter_upwards [null s μ (Prescription.poles κ θ)] with q hq ht
  have hf := travels hg.toSolution ht
  have hm : 0 < (Reduced.charge s.K μ).twist := s.positive
  obtain ⟨x,hx⟩ := destination hg hs hm hf
  have ha := hq x hx (momentum hg hm hf)
  exact FreeFall.arrival (free s μ q) hs
    ((represents hg).tail (s := s) (a := track s μ q) ht) hx (not_not.mp ha)

end
end Tidal.Arrivals
