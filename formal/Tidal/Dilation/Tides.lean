import Tidal.Dilation.Model

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Dilation
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame Quadrature
open scoped ContDiff Classical

variable {s m : Model} {a b c d k t x y : ℝ} {p : Point} {u v : Frame.Vector}

namespace Related
variable (h : Related s m k)
include h

theorem index (p : Point) : m.index p = s.index p := by
  rw [m.index_eq,s.index_eq,h.same]

theorem normalized (p : Point) : m.tidal p = s.tidal p := by
  rw [m.tidal_eq,s.tidal_eq,h.same]

theorem units (p : Point) :
    ((m.N p:ℂ)^2)⁻¹ = (k:ℂ)^2*((s.N p:ℂ)^2)⁻¹ := by
  rw [← h.lapse,Complex.ofReal_mul,mul_pow,mul_inv]
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hk),one_mul]

theorem measured (p : Point) : m.physical p = (k:ℂ)^2 • s.physical p := by
  rw [Model.physical,Model.physical,m.measured,s.measured,h.jet,h.units,smul_smul]

theorem observer (p : Point) (e : Axis → Boost.Four) :
    m.rest p e = (k:ℂ)^2 • s.rest p e := by
  rw [Model.rest,Model.rest,h.jet,h.units,smul_smul]

theorem trace (p : Point) : m.scalar p = (k:ℂ)^4*s.scalar p := by
  rw [m.scalar_eq,s.scalar_eq,h.normalized,h.expansion,Complex.ofReal_mul,mul_pow,mul_assoc]

end Related

end
end Tidal.Dilation
