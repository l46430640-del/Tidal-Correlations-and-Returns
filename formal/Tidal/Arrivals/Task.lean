import Tidal.Arrivals.Retained

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Arrivals
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

structure Request (S : Set ℝ) (f : ℝ → ℝ) : Prop where
  region : NullMeasurableSet S volume
  values : AEMeasurable f volume
  ordered : ∀ x, 1 ≤ f x

theorem Request.tag (h : Request S f) : Prescription.Profile (Prescription.tag S f) :=
  Prescription.tag_profile h.region h.values h.ordered

/-- At each selected label the prescription holds on a neighborhood,
with the target evaluated at the label itself. -/
def Standing (s : Model) (W : World) (J S : Set ℝ) (f : ℝ → ℝ) (ε x : ℝ) :=
  (x ∈ S → ∀ᶠ y in 𝓝 x, Mosaic.Tail W s.g (fun _ => y) ∧ Records.Returns s y) ∧
  (x ∉ S → ∀ᶠ y in 𝓝 x, y ∈ J ∧ |Island.parameter s.g y - f x| < ε)

def Moving (s : Model) (W : World) (S : Set ℝ) (f : ℝ → ℝ) (ε x : ℝ) (μ q : Plane) :=
  (x ∈ S → (∃ n : ℤ, Mosaic.Tail W s.g (fun t => track s μ q t + n • s.P)) ∧
    Oscillates s μ q) ∧
  (x ∉ S → Stops s μ q ∧ |speed s μ q - f x| < ε)

theorem stand (hf : Request S f)
    (h : Prescription.Successful W s.g J x (Prescription.tag S f x) ε)
    (hr : ∀ᶠ y in 𝓝 x, Mosaic.Tail W s.g (fun _ => y) → Records.Returns s y)
    (hi : x ∈ J → J ∈ 𝓝 x) (hk : Island.Kasner s.g J) :
    Standing s W J S f ε x := by
  constructor
  · intro hx
    rw [show Prescription.tag S f x = 0 by simp [Prescription.tag,hx]] at h
    have he := (h.resolve_right (fun hq => by linarith only [hq.1])).2
    exact (he.and hr).mono fun _ hh => ⟨hh.1,hh.2 hh.1⟩
  intro hx
  rw [show Prescription.tag S f x = f x by simp [Prescription.tag,hx]] at h
  obtain ⟨_,hj,he⟩ := h.resolve_left (fun hq => by linarith only [hq.1,hf.ordered x])
  have hc : ContinuousAt (fun y => |Island.parameter s.g y - f x|) x :=
    ((hk.terminal x hj).regular.sub continuousAt_const).abs
  filter_upwards [hi hj,hc.eventually (gt_mem_nhds he)] with y hy hu
  exact ⟨hy,hu⟩

theorem move {R : Prop} (hf : Request S f)
    (h : (Prescription.tag S f x = 0 ∧ R) ∨
      (1 ≤ Prescription.tag S f x ∧ ∃ v, Island.Fall s.g (track s μ q) v ∧
        |v-Prescription.tag S f x| < ε))
    (hr : R → (∃ n : ℤ, Mosaic.Tail W s.g (fun t => track s μ q t + n • s.P)) ∧
      Oscillates s μ q) :
    Moving s W S f ε x μ q := by
  constructor
  · intro hx
    rw [show Prescription.tag S f x = 0 by simp [Prescription.tag,hx]] at h
    exact hr (h.resolve_right (fun hq => by linarith only [hq.1])).2
  intro hx
  rw [show Prescription.tag S f x = f x by simp [Prescription.tag,hx]] at h
  obtain ⟨_,v,hv,he⟩ := h.resolve_left (fun hq => by linarith only [hq.1,hf.ordered x])
  have hv' : speed s μ q = v := (Prescription.final_eq hv).1
  rw [Stops,hv']
  exact ⟨settles hv,he⟩

end
end Tidal.Arrivals
