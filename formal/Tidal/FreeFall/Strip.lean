import Tidal.FreeFall.Phase
import Tidal.FreeFall.Confined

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

open Replica
variable {z : Reference} {C τ : ℝ} {w : Turn.Orbit}

variable {J K : Set ℝ} {G W : World}

theorem horizon (hh : Represents z W) (hs : Generic.Survey z.o C)
    (h : Insertion.From E W s.g J) :
    ∃ R V : ℝ → ℝ, Horizon.Remaining R V ∧
      ∀ᶠ t in atTop, ∀ y ∈ J, AreaWave.a s.g.v (t,y) = V t := by
  have ⟨_,G,hg,_⟩ := hh
  obtain ⟨R,hR⟩ := hg.travel (Exposure.regular hs)
  refine ⟨R,_,hR,?_⟩
  apply Records.forward z
  filter_upwards [eventually_ge_atTop z.o.a,z.late.eventually (eventually_ge_atTop E)]
    with t ht he y hy
  exact (hh.copy (s := s) ht (h _ he y hy)).speed.trans (hg.light ht 0).symm

def elapsedFrom (s : Model) (a : ℝ) (α : ℝ → ℝ) (u : ℝ → Velocity) :=
  primitive a (rate s α u)

def Complete (s : Model) (a : ℝ) (α : ℝ → ℝ) (u : ℝ → Velocity) :=
  let f := elapsedFrom s a α u
  Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
  Records.Flight s α (Summits.remaining f)

theorem onboard (h : ∀ t ≥ a, Parallel s α u t) (hs : Generic.Survey z.o C)
    (hc : Records.Copies s z α) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (z.angle y) ≠ 0)
    (hm : ∀ᶠ t in atTop, α t ∈ J) : Complete s a α u := by
  have hv : Records.Causal s α := (eventually_ge_atTop a).mono fun _ ht => (h _ ht).speed
  obtain ⟨δ,hd,ha⟩ := Records.margin hj ho hm
  have hp := Records.path hc hv hd ha
  have hq := duration (s := {s with A := a}) (α := α) (u := u) h hs hc
  exact ⟨hq.1,Records.flight hs hp hc hq.2⟩

def Late (s : Model) (K : Set ℝ) :=
  ∀ᶠ a in atTop, ∀ α : ℝ → ℝ, α a ∈ K →
    (Island.Causal s.g a α → Records.Laws s α .curvature ∧ Records.Sampling s α) ∧
    ∀ u, (∀ t ≥ a, Parallel s α u t) → Complete s a α u

theorem late (hh : Represents z W) (hs : Generic.Survey z.o C)
    (h : Insertion.From E W s.g J) (hj : IsCompact J) (ho : ∀ y ∈ J, sin (z.angle y) ≠ 0)
    (hd : 0 < d) (hk : ∀ x ∈ K, ∀ y, |y-x| ≤ d → y ∈ J) : Late s K := by
  obtain ⟨R,V,hr,hv⟩ := horizon (s := s) hh hs h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  filter_upwards [hr.limit.eventually (gt_mem_nhds hd),eventually_ge_atTop N] with a ha hn α hx
  have hm (hc : Island.Causal s.g a α) : ∀ᶠ t in atTop, α t ∈ J :=
    (eventually_ge_atTop a).mono fun _ ht =>
      trapped (s := s) hr ha hc (fun t he => hN t (hn.trans he)) (hk _ hx) _ ht
  constructor
  · exact fun hc => (Records.arc (s := s) (hh.protected h) hs hj ho).2 α
      ((eventually_ge_atTop a).mono hc) (hm hc)
  intro u hu
  have ht := hm (fun _ ht => (hu _ ht).speed)
  have he : Mosaic.Tail W s.g α := by
    filter_upwards [eventually_ge_atTop E,ht] with t te tx using h t te _ tx
  exact onboard hu hs (hh.tail he) hj ho ht

end
end Tidal.FreeFall
