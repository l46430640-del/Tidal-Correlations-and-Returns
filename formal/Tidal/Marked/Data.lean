import Tidal.Marked.Metric
import Tidal.Regularity.Compact

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Marked
noncomputable section
open scoped NNReal

open Real Quadrature Reduced Regularity
open scoped ContDiff ENat
variable {P A K x t : ℝ} {b : Base} {g : World} {p : Weaver.Point}
open Stability (partials Levels)
variable {v w : Marked.Vector} {u : View} {H : View → ℝ}
  {α : Type*} {l : Filter α} {Y₀ : α → World} {U : Set Weaver.Point}

def spatialMetric (A K : ℝ) (b : Base) (g : World) (v w : Marked.Vector) :=
  spatial K v w ∘ here A K b g

def expansion (A K : ℝ) (b : Base) (g : World) (v w : Marked.Vector) (p : Weaver.Point) :=
  -Weaver.rad (spatialMetric A K b g v w) p / (2*N K (here A K b g p))

def form (K : ℝ) (v w : Marked.Vector) (u : Values (Levels Slot)) :=
  -response (attach system (smooth_current K)) (1,0) (spatial K v w) u / (2*N K (old u))

theorem smooth_form (hK : 0 < K) (v w : Marked.Vector) : ContDiff ℝ ∞ (form K v w) := by
  have ho : ContDiff ℝ ∞ (old (ι := Slot)) :=
    contDiff_fst.prodMk ((Stability.smooth_layer 0).comp contDiff_snd)
  exact (smooth_response _ _ (smooth_spatial K v w)).neg.div
    (contDiff_const.mul ((smooth_lapse K).comp ho))
    (fun u => mul_ne_zero two_ne_zero (lapse_pos hK (old u)).ne')

theorem measured (hg : Solution P g) (hb : Start P b) (A K : ℝ) (v w : Marked.Vector) :
    expansion A K b g v w = form K v w ∘ view (lift (fields A K b g)) := by
  change (fun p => -Weaver.diff (1,0) (spatial K v w ∘ view (fields A K b g)) p /
    (2*N K (here A K b g p))) = _
  rw [respond (evolves hg hb A K) (smooth_spatial K v w)]
  rfl

structure Converges (l : Filter α) (A K : ℝ) (b : Base) (Y₀ : α → World) (g : World) : Prop where
  length : SmoothLimit l (fun i => width K ∘ here A K b (Y₀ i)) (width K ∘ here A K b g)
  lapse : SmoothLimit l (fun i => N K ∘ here A K b (Y₀ i)) (N K ∘ here A K b g)
  metric : ∀ v w, SmoothLimit l (fun i => spatialMetric A K b (Y₀ i) v w)
    (spatialMetric A K b g v w)
  secondForm : ∀ v w, SmoothLimit l (fun i => expansion A K b (Y₀ i) v w)
    (expansion A K b g v w)

theorem geometry (hp : 0 < P) (hK : 0 < K) (hg : Solution P g) (hb : Start P b)
    (hy : ∀ i, Solution P (Y₀ i)) (ha : Approaches l A (fun i => full (Y₀ i)) (full g)) :
    Converges l A K b Y₀ g := by
  have hf := evolves hg hb A K
  have hF := fun i => evolves (hy i) hb A K
  have he := ha.extend (current K) b
  refine ⟨he.read hp hf hF (smooth_width K),he.read hp hf hF (smooth_lapse K),
    fun v w => he.read hp hf hF (smooth_spatial K v w),fun v w => ?_⟩
  simp_rw [measured hg hb,fun i => measured (hy i) hb A K v w]
  exact (he.prolonged hf hF).read hp (Stability.prolong hf (0,1))
    (fun i => Stability.prolong (hF i) (0,1)) (smooth_form hK v w)

/-- Coordinate point and all mixed derivatives of the lapse, spatial
metric and expansion. Strict tests may be local on this product space. -/
abbrev Directions := List Weaver.Point
abbrev Forms := Marked.Vector → Marked.Vector → Directions → ℝ
abbrev Readout := Weaver.Point × (Directions → ℝ) × Forms × Forms

def readout (A K : ℝ) (b : Base) (g : World) (p : Weaver.Point) : Readout :=
  (p,fun vs => partials (N K ∘ here A K b g) vs p,
    fun v w vs => partials (spatialMetric A K b g v w) vs p,
    fun v w vs => partials (expansion A K b g v w) vs p)

theorem Converges.joint (h : Converges l A K b Y₀ g) (p : Weaver.Point) :
    Tendsto (Function.uncurry fun i => readout A K b (Y₀ i)) (l ×ˢ 𝓝 p)
      (𝓝 (readout A K b g p)) := by
  refine tendsto_snd.prodMk_nhds ((tendsto_pi_nhds.mpr fun vs => h.lapse.near vs p).prodMk_nhds
    (Tendsto.prodMk_nhds ?_ ?_))
  · exact tendsto_pi_nhds.mpr fun v => tendsto_pi_nhds.mpr fun w =>
      tendsto_pi_nhds.mpr fun vs => (h.metric v w).near vs p
  exact tendsto_pi_nhds.mpr fun v => tendsto_pi_nhds.mpr fun w =>
    tendsto_pi_nhds.mpr fun vs => (h.secondForm v w).near vs p

theorem Converges.strict (h : Converges l A K b Y₀ g) (hc : IsCompact U) {V : Set Readout}
    (hv : ∀ p ∈ U, V ∈ 𝓝 (readout A K b g p)) :
    ∀ᶠ i in l, ∀ p ∈ U, readout A K b (Y₀ i) p ∈ V :=
  preserve hc (fun p _ => h.joint p) hv

end
end Tidal.Marked
