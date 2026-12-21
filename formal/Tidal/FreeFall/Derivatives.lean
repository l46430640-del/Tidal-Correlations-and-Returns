import Tidal.FreeFall.Shell

open Set Filter Topology Metric MeasureTheory
namespace Tidal.FreeFall
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot AreaWave
open Particle (Velocity acceleration)
open scoped ContDiff ENat Classical
variable {s : Model} {μ q : Plane} {p : Point} {h : Form} {ρ t x E d a b c D : ℝ}
  {γ : ℝ → Plane} {u : ℝ → Velocity} {r : Frame.Rates} {F : Scalar}

/-- Derivatives of the Killing contributions to the Hamiltonian in one base direction. -/
theorem components {v : Point} (μ : Plane)
    (hl : Along p v s.N (a*s.N p)) (hu : Along p v s.U (b*s.U p))
    (hv : Along p v s.V (c*s.V p)) (hq : Along p v s.g.q (2*d*factor s.g.f p)) :
    let h := form s μ
    Along p v h.m ((a-b)*h.m p) ∧
    Along p v h.k ((a-c)*h.k p-2*d*h.m p) := by
  have hm : (form s μ).m = fun z => s.N z*(μ 0/s.U z) :=
    funext fun z => (initial s μ z).2.1
  have hk : (form s μ).k = fun z => s.N z*((μ 1-μ 0*s.g.q z)/s.V z) :=
    funext fun z => (initial s μ z).2.2
  dsimp only
  rw [hm,hk]
  have h₁ := s.Upos p
  have h₂ := s.Vpos p
  constructor
  · apply (hl.mul ((Along.const _ _ _).div hu h₁.ne')).eq
    field_simp
    ring
  apply (hl.mul (((Along.const _ _ _).sub
    ((Along.const _ _ _).mul hq)).div hv h₂.ne')).eq
  have hf : factor s.g.f p = s.V p/s.U p := by
    rw [← s.ratio,mul_div_cancel_left₀ _ h₁.ne']
  rw [hf]
  field_simp
  ring

end
end Tidal.FreeFall
