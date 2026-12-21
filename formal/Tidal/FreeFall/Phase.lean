import Tidal.FreeFall.Frequency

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

def rotate (z : Reference) (a : ℝ) : Reference := { z with θ := z.θ+exp z.κ*a }

theorem rotated (z : Reference) (a y : ℝ) :
    (rotate z a).angle y = z.angle (y+a) := by
  simp only [rotate,Reference.angle]
  ring

theorem change_lift {n : ℤ} (h : Copy s z t (x + n • s.P)) :
    Copy s (rotate z (n • s.P)) t x := by
  refine ⟨h.1,?_⟩
  have hc : Tendsto (fun x => x + n • s.P) (𝓝 x) (𝓝 (x + n • s.P)) :=
    (continuous_id.add continuous_const).tendsto x
  filter_upwards [hc.eventually h.2] with y he
  have hv : s.g.v (z.site t (y + n • s.P)) = s.g.v (z.site t y) :=
    (s.solution.driven.period (z.clock t)).zsmul n y
  have hf : s.g.f (z.site t (y + n • s.P)) = s.g.f (z.site t y) :=
    (s.solution.first.loop (z.clock t)).zsmul n y
  have hq : s.g.q (z.site t (y + n • s.P)) = s.g.q (z.site t y) :=
    (s.solution.second.loop (z.clock t)).zsmul n y
  rw [hv,hf,hq] at he
  rw [rotated]
  refine ⟨?_,he.2⟩
  have hh := he.1
  change _ = Meridian.image _ (pose _ _ ((rotate z (n • s.P)).angle y))
  rw [rotated]
  exact hh

theorem stays {W : World} (h : Geodesic s α u) (hs : Insertion.Source s.P W)
    (ht : Insertion.Stays s.P W s.g α) : Records.Flight s α (left s α u) := by
  obtain ⟨n,hg,y,hy,he⟩ := ht
  obtain ⟨z,C,hz⟩ := typical hs
  have hc : Records.Copies s (rotate z (n • s.P)) α :=
    (hz.represents.tail hg).mono fun _ hi => change_lift hi
  apply arrival h (z := rotate z (n • s.P)) hz.survey hc
    (show Tendsto α atTop (𝓝 (y-n • s.P)) by simpa using he.sub_const (n • s.P))
  rw [rotated,sub_add_cancel]
  exact hz.off y hy

end
end Tidal.FreeFall
