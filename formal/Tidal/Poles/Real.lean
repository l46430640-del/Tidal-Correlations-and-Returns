import Tidal.Rigidity.Patch
import Tidal.Particle.Integrals

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

/-! A real, symmetric, trace-free three by three matrix has
index in [0,1]. Complete a square against its trace-free square
instead of choosing an orthonormal eigenbasis. -/

def square (m : Sym ℝ) :=
  m.xx^2+m.yy^2+m.bb^2+2*(m.xy^2+m.xb^2+m.yb^2)

def residual (m : Sym ℝ) (x : ℝ) : Sym ℝ :=
  ⟨m.xx^2+m.xy^2+m.xb^2 - 2*I m/3 - x*m.xx,
   m.xx*m.xy+m.xy*m.yy+m.xb*m.yb - x*m.xy,
   m.xx*m.xb+m.xy*m.yb+m.xb*m.bb - x*m.xb,
   m.xy^2+m.yy^2+m.yb^2 - 2*I m/3 - x*m.yy,
   m.xy*m.xb+m.yy*m.yb+m.yb*m.bb - x*m.yb,
   m.xb^2+m.yb^2+m.bb^2 - 2*I m/3 - x*m.bb⟩

variable {m : Sym ℝ} (ht : m.xx + m.yy + m.bb = 0)
include ht

theorem twice : square m = 2*I m := by
  simp only [square,I,minor]
  linear_combination (m.yy+m.bb-m.xx)*ht

theorem complete (x : ℝ) :
    square (residual m x) = 2*I m^2/3-6*x*J m+2*x^2*I m := by
  simp only [square,residual,I,J,minor,show m.bb = -(m.xx+m.yy) by linarith only [ht]]
  ring

theorem interval (hi : 0 < I m) : Pencil.index (I m) (J m) ∈ Icc (0:ℝ) 1 := by
  have hh : 0 ≤ square (residual m (3*J m/(2*I m))) := by unfold square; positivity
  rw [complete ht] at hh
  rw [Pencil.index]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  field_simp at hh
  linarith

end
end Tidal.Poles
