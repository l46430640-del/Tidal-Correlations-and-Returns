import Tidal.Chronicles.Physical
import Tidal.Images.Strength

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

def intensity (o : Orbit) (ψ : ℝ → ℝ) (t : ℝ) := Prism.intensity o t (ψ t)

theorem intensity_shift (h : Later o w d) (ht : 0 ≤ t) :
    intensity o ψ (t+d) = intensity w (shift d ψ) t := by
  rw [intensity,intensity,Prism.intensity,Prism.intensity,Surge.observation,Surge.observation,
    h.pose ht,h.lapse ht]
  rfl

def Visible (E : Set ℝ) (F : ℝ → ℝ) (o : Orbit) (ψ l r : ℝ → ℝ) :=
  ∀ᶠ t in atTop, t ∈ E → F t ∈ Icc (5/2:ℝ) 3 →
    (observe o ψ (l t)).re ∈ Ioo (44/100:ℝ) (56/100) ∧
    (observe o ψ (r t)).re ∈ Ioo (70/100:ℝ) (89/100) ∧
    13/100 < intensity o ψ (l t) ∧ 1/5 < intensity o ψ (r t)

theorem visible (e : Origin o C d a x J) (s : Live a d R E F) (p : Path o ψ δ) :
    Visible E F o ψ (prior a R d) (next a R d) := by
  have ht := Images.visible e.control (journey e.later p) (Stream.precise s).accurate
  filter_upwards [covers s,eventual s ((identifies s d).and ((Passage.bands a).and ht))]
    with t hc he hz hu
  obtain ⟨i,rfl⟩ := hc.mp hz
  obtain ⟨hi,hb,hg⟩ := he i rfl
  have hl := e.later.start.ge.trans hb.left.1.active
  have hr := e.later.start.ge.trans hb.right.1.active
  rw [prior,next,hi,measurement e.later hl,measurement e.later hr,
    intensity_shift e.later hl,intensity_shift e.later hr]
  exact hg hu

end
end Tidal.Chronicles
