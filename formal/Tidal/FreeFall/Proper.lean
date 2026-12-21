import Tidal.FreeFall.Velocity
import Tidal.Geometry.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

open Axis
variable {α : ℝ → ℝ} {v : Velocity}

def Geodesic (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) :=
  ∀ t ≥ s.A, Parallel s α u t

def rate (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  s.N (t,α t)/(u t).G

def elapsed (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) := primitive s.A (rate s α u)
def left (s : Model) (α : ℝ → ℝ) (u : ℝ → Velocity) (t : ℝ) :=
  limUnder atTop (elapsed s α u) - elapsed s α u t

theorem Parallel.site (h : Parallel s α u t) :
    ContinuousAt (fun a => (a,α a)) t :=
  continuousAt_id.prodMk h.2.1.continuousAt

theorem Parallel.continuous (h : Parallel s α u t) :
    ContinuousAt (rate s α u) t := by
  have hg : ContinuousAt (fun a => (u a).G) t := (h.2.2 O).continuousAt
  exact (s.smooth_N.continuous.continuousAt.comp h.site).div hg h.1.1.ne'

theorem Geodesic.delapsed (h : Geodesic s α u) (ht : s.A ≤ t) :
    HasDerivAt (FreeFall.elapsed s α u) (rate s α u t) t :=
  primitive_deriv (fun _ ha => (h _ ha).continuous.continuousWithinAt) ht

theorem Geodesic.strict (h : Geodesic s α u) :
    StrictMonoOn (elapsed s α u) (Ici s.A) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ ht => (h.delapsed ht).continuousAt.continuousWithinAt
  intro t ht
  have hi := interior_subset ht
  rw [(h.delapsed hi).deriv]
  exact div_pos (s.Npos _) (h _ hi).1.1

theorem Parallel.speed (h : Parallel s α u t) :
    ∃ w, HasDerivAt α w t ∧ |w| ≤ AreaWave.a s.g.v (t,α t) := by
  refine ⟨_,h.2.1,?_⟩
  have hv := h.1
  rw [abs_mul,abs_of_pos (a_pos ..)]
  apply mul_le_of_le_one_right (a_pos ..).le
  rw [abs_div,abs_of_pos hv.1,div_le_one hv.1]
  exact (Particle.Velocity.spatial hv).2.2.2.le

def rider (s : Model) (μ q : Plane) :=
  Reduced.rider s.solution s.period s.positive s.A (μ,q)

theorem drive (s : Model) (μ q : Plane) (ht : s.A ≤ t) :
    Flight (form s μ) (rider s μ q) t :=
  Reduced.track_flies s.solution s.period
    (show 0 < (Reduced.charge s.K μ).twist from s.positive) t q _ ⟨ht,le_rfl⟩

theorem follows (s : Model) (μ q : Plane) :
    Geodesic s (line (rider s μ q)) (velocity (form s μ) (rider s μ q)) :=
  fun _ ht => parallel (drive _ _ _ ht)

end
end Tidal.FreeFall
