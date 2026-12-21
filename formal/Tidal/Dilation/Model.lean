import Tidal.Geometry.Rest
import Tidal.Geometry.Evolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

/-- The twist may be changed on the same marked lattice. In a
comparison we allow both initial connection forms to vary freely. -/
structure Related (s m : Model) (k : ℝ) : Prop where
  pos : 0 < k
  same : m.g = s.g
  twist : m.K = k*s.K

def change (s : Model) (hk : 0 < k) : Model :=
  { s with
    K := k*s.K
    b := fun i x => s.b i x/k
    positive := mul_pos hk s.positive
    initial := ⟨fun i => (s.initial.smooth i).div_const _,
      fun i x => congrArg (·/k) (s.initial.loop i x)⟩ }

theorem related (s : Model) (hk : 0 < k) : Related s (change s hk) k :=
  ⟨hk,rfl,rfl⟩

namespace Related
variable (h : Related s m k)
include h

theorem lapse (p : Point) : k*m.N p = s.N p := by
  simp only [Model.N,Model.D,Model.V,h.same,h.twist]
  have := h.pos
  have := s.positive
  field_simp

theorem width (p : Point) : k*m.Bx p = s.Bx p := by
  rw [Model.Bx,← mul_div_assoc,h.lapse,h.same]
  rfl

theorem twist_rate (p : Point) : k*m.spin p = s.spin p := by
  rw [Model.spin,Model.spin,h.same,h.twist]
  have := h.pos
  have := s.positive
  field_simp

theorem rates (p : Point) : m.rates p = s.rates p := by
  simp only [Model.rates,Model.D,h.same]

theorem jet (p : Point) : m.jet p = s.jet p := by
  simp only [Model.jet,Model.D,Model.Xd,h.same]

theorem expansion (p : Point) : m.theta p = k*s.theta p := by
  rw [Model.theta,Model.theta,m.sum_eq,s.sum_eq,h.rates,← h.lapse]
  have := h.pos
  have := m.Npos p
  field_simp

end Related

end
end Tidal.Dilation
