import Tidal.Replica.Peak
import Tidal.Passage.Axial
import Tidal.Passage.Moving

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Passage

namespace Copy
variable (h : Copy s r t x)
include h

theorem volume_rate :
    r.o.n t * s.sum (r.site t x) = gain r.o (r.angle x) t/2 := by
  rw [← h.sum,← rate_eq,mul_div_cancel_left₀ _ two_ne_zero]; rfl

theorem axial :
    s.pi (r.site t x) 0 0 = Passage.axial r.o (r.angle x) t := by
  rw [h.shape,Passage.axial,← rate_eq]
  change -(-r.o.p t*tilt (r.o.s t) (r.angle x)/2)/tr (pose r.o t (r.angle x)).rates = _
  ring

theorem curve :
    s.curved (r.site t x) =
      2*r.o.e t*spin (r.o.s t) (r.angle x)^2 / gain r.o (r.angle x) t^2 := by
  have hn := r.o.npos h.1
  have hs := s.sum_pos (r.site t x)
  rw [s.curvature_fraction,h.components.2.1,h.components.2.2.2.1,
    show gain r.o (r.angle x) t = 2*(r.o.n t*s.sum (r.site t x)) by linarith only [h.volume_rate]]
  simp only [Reference.polar,pose,Polar.rates,Turn.Orbit.e]
  field_simp
  ring

theorem intrinsic :
    s.curved (r.site t x)*(s.sum (r.site t x)*r.o.n t) = action r.o (r.angle x) t := by
  have hg := gain_pos h.1 (r.angle x)
  rw [h.curve,mul_comm (s.sum _),h.volume_rate,action]
  field_simp

theorem peak_curved (hh : tilt (r.o.s t) (r.angle x) = 0) :
    s.curved (r.site t x) = r.o.e t/(2*r.o.h t^2) ∧
    s.curved (r.site t x) = √(2/3*Optics.electric (s.physical (r.site t x))) /
      (s.theta (r.site t x))^2 := by
  have hu := r.positive s
  have hz : spin (r.o.s t) (r.angle x)^2 = 1 := by simpa [hh] using angle_unit (r.o.s t) (r.angle x)
  have hc : s.curved (r.site t x) = r.o.e t/(2*r.o.h t^2) := by
    rw [h.curve,hz,gain,gate,hh,mul_zero,sub_zero]
    ring
  refine ⟨hc,?_⟩
  have he : Optics.electric (s.physical (r.site t x)) =
      (r.units s^2)^2 * Optics.electric (Surge.observation r.o t (r.angle x)) := by
    rw [h.physical,← Complex.ofReal_pow]
    simp only [Optics.electric,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_pow,← Finset.mul_sum]
    rfl
  rw [hc,he,mul_left_comm (2/3:ℝ),sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _),
    h.expansion,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hu.ne')]
  exact (Passage.reading h.1 hh).symm

theorem quotient :
    Passage.quotient (s.scalar (r.site t x)) =
      Passage.quotient (Rigidity.scalar r.o (t,r.angle x)) := by
  have hu := pow_pos (r.positive s) 4
  rw [h.scalar,← Complex.ofReal_pow,Passage.quotient,Passage.quotient,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_mul,sub_zero,
    add_zero,abs_mul,abs_of_pos hu,← mul_neg,mul_div_mul_left _ _ hu.ne']


end Copy

end
end Tidal.Replica
