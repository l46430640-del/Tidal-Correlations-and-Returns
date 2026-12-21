import Tidal.Replica.Inference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}
open Passage Shadow Panorama
variable {z : Train} {i : ℕ} {γ : ℝ → ℝ} {δ : ℝ}

open Zoom (Dir partials)

def Fit (s : Model) (r : Reference) (a t x M ρ ε : ℝ) (p : List Dir) (g : Zoom.Rotation) :=
  Embedded s r a t x M ρ ∧ Inside s r a t x (M+1) ∧
  ∀ ξ η i j u v, |u| ≤ M → |v| ≤ M →
    |partials p (component s r a t x i j ξ η) u v - partials p (g.componentAt i j) u v| ≤ ε

variable (hc : Cylinder s r E J) (hr : z.o = r.o)
  (ha : r.o.a ≤ a) (he : E < r.clock a) (hδ : 0 < δ) (hM : 0 ≤ M) (hρ : 0 < ρ)
include hc ha he hδ hM hρ

theorem Cylinder.ready (p : List Dir) :
    ∀ᶠ t in atTop, ∀ x, (∀ y, |y-x| < δ → y ∈ J) →
      ∀ g ε, Fits (r.chart t x) g M ε p → Fit s r a t x M ρ ε p g := by
  filter_upwards [periods s r hM hρ,hc.boxes ha he (M+1) hδ] with t ht hv x hx g ε hf
  exact ⟨ht a x,hv _ hx,fun ξ η i j u v hu hw => (hv _ hx).estimate hf ξ η i j hu hw⟩

include hr

/-- The parameter can be extracted at a different point of the
same sweep, including on a moving worldline. -/
theorem Cylinder.profile (p : List Dir) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (incoming z i) (outgoing z i),
      ∀ x, (∀ y, |y-x| < δ → y ∈ J) → ∀ b, ∀ e : Estimate z i b,
        ∃ g : Zoom.Rotation, g.m = Panorama.profile z i e.large (angle_unit (z.o.s t) (r.angle x)) ∧
          Fit s r a t x M ρ (Surge.small z i*C) p g := by
  obtain ⟨C,hC,hs⟩ := throughout z hM p
  refine ⟨C,hC,?_⟩
  filter_upwards [interval z (hc.ready ha he hδ hM hρ p),hs] with i hi hv t ht x hx b e
  obtain ⟨g,hg,hfit⟩ := hv t ht r.offset (r.angle x) b e
  rw [Zoom.chartAt,hr] at hfit
  exact ⟨g,hg,hi t ht x hx g _ hfit⟩

theorem Cylinder.ends (p : List Dir) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ x, (∀ y, |y-x| < δ → y ∈ J) →
      d ≤ |sin (r.angle x)| → ∀ b, Estimate z i b → ∀ σ : Zoom.Side,
        ∃ g : Zoom.Rotation, g.m.N = major b ∧ g.m.P*g.m.h/2 = σ.sign*radius b ∧ g.m.z = 0 ∧
          Fit s r a (endpoint z i σ) x M ρ (tolerance z i d*C) p g := by
  obtain ⟨C,hC,hs⟩ := Panorama.windows z hd hM p
  refine ⟨C,hC,?_⟩
  filter_upwards [bands z,interval z (hc.ready ha he hδ hM hρ p),hs]
    with i hf hi hv x hx hd' b e σ
  obtain ⟨g,hg,hn,hz,hfit⟩ := hv r.offset (r.angle x) b hd' e σ
  have ht : endpoint z i σ ∈ Icc (incoming z i) (outgoing z i) := by
    cases σ
    · exact left_mem_Icc.mpr hf.ordered.le
    exact right_mem_Icc.mpr hf.ordered.le
  rw [Zoom.chartAt,hr] at hfit
  exact ⟨g,hg,hn,hz,hi _ ht x hx g _ hfit⟩

end
end Tidal.Replica
