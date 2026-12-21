import Tidal.Geometry.Rows
import Tidal.Reduced.Traveller
import Tidal.Particle.Along

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

def form (s : Model) (μ : Plane) := Pilot.metric s.g (Reduced.charge s.K μ)
def site (γ : ℝ → Plane) (t : ℝ) : Point := (t,γ t 0)
def shell (h : Form) (p : Point) (ρ : ℝ) : Velocity :=
  ⟨h.ham p ρ/h.l p,h.m p/h.l p,h.k p/h.l p,h.speed p*ρ/h.l p⟩

def velocity (h : Form) (γ : ℝ → Plane) (t : ℝ) := shell h (site γ t) (γ t 1)

theorem valid (s : Model) (μ : Plane) : Form.Valid s.P (form s μ) :=
  Pilot.valid s.solution s.positive

theorem unit (hl : 0 < h.l p) (ρ : ℝ) : (shell h p ρ).unit := by
  refine ⟨div_pos (Form.ham_pos hl _) hl,?_⟩
  simp only [shell,div_pow,Form.sq hl,Form.square]
  field_simp

theorem angle (hl : 0 < h.l p) (ρ : ℝ) :
    h.angle p ρ = h.speed p*((shell h p ρ).b/(shell h p ρ).G) := by
  rw [shell,Form.angle,div_div_div_cancel_right₀ hl.ne']

theorem initial (s : Model) (μ : Plane) (p : Point) :
    (form s μ).l p = s.N p ∧ (form s μ).m p = s.N p * (μ 0 / s.U p) ∧
    (form s μ).k p = s.N p * ((μ 1-μ 0*s.g.q p)/s.V p) := by
  refine ⟨rfl,?_,?_⟩
  · change Pilot.weight s.g (Reduced.charge s.K μ) p * (μ 0 * factor s.g.f p) =
      Pilot.weight s.g (Reduced.charge s.K μ) p * s.V p * (μ 0 / s.U p)
    rw [← s.ratio]
    have := s.Upos p
    field_simp
  change Pilot.weight s.g (Reduced.charge s.K μ) p * (μ 1-μ 0*s.g.q p) =
    Pilot.weight s.g (Reduced.charge s.K μ) p * s.V p * ((μ 1-μ 0*s.g.q p)/s.V p)
  have := s.Vpos p
  field_simp

theorem charges (s : Model) (μ : Plane) (p : Point) (ρ : ℝ) :
    let v := shell (form s μ) p ρ
    s.U p*v.x = μ 0 ∧ s.V p*v.y+s.g.q p*μ 0 = μ 1 ∧ s.Bx p*v.b = ρ := by
  obtain ⟨h₁,h₂,h₃⟩ := initial s μ p
  have := s.Npos p
  have hu := s.Upos p
  have hv := s.Vpos p
  have hb := s.Bpos p
  simp only [shell,h₁,h₂,h₃,show (form s μ).speed p = s.N p/s.Bx p from (s.light p).symm]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

end
end Tidal.FreeFall
