import Tidal.Optical.Hamilton

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

theorem mass_term (w : Point) :
    square w - form w.2 (numerator w) = w.1 0*w.1 5*height w := by
  simp only [square,numerator,form_apply,Matrix.cons_val,first,second,transverse,residual]
  ring

theorem density {w : Point} (h : w ∈ regular) :
    action form energy field w = w.1 9 / √(square w) * (w.1 0*w.1 5*height w) := by
  have he : 0 < square w := h
  have hp := (sqrt_pos.mpr he).ne'
  simp only [action,energy,field,map_smul,smul_eq_mul,← mass_term]
  field_simp
  rw [sq_sqrt he.le]

end
end Tidal.Optical
