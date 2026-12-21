import Tidal.Replica.Tides
import Tidal.Geometry.Rest
import Tidal.Surge.Magnetic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

namespace Copy
variable (h : Copy s r t x)
include h

theorem peak_difference (hh : tilt (r.o.s t) (r.angle x) = 0)
    {e : Axis → Boost.Four} (he : Gauge.Ortho e) :
    Optics.electric (s.rest (r.site t x) e) < Optics.magnetic (s.rest (r.site t x) e) := by
  rw [← sub_neg, s.difference _ he,h.scalar,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_neg_of_pos_of_neg (pow_pos (r.positive s) _) (Surge.peak_negative h.1 hh)

theorem magnetic (ha : sin (r.angle x) ≠ 0) (hp : Taub.ξ (r.o.s t) (r.angle x) = 0)
    {e : Axis → Boost.Four} (he : Gauge.Ortho e) :
    Optics.electric (s.rest (r.site t x) e) < Optics.magnetic (s.rest (r.site t x) e) :=
  h.peak_difference (Surge.at_peak ha hp).1 he

theorem normal_ratio :
    Optics.balance (s.physical (r.site t x)) = Optics.balance (Surge.observation r.o t (r.angle x)) := by
  rw [h.physical,← Complex.ofReal_pow,Optics.balance_scale _ (pow_ne_zero _ (r.positive s).ne')]
  rfl

theorem peak_ratio (ha : sin (r.angle x) ≠ 0) (hp : Taub.ξ (r.o.s t) (r.angle x) = 0) :
    1 < Optics.balance (s.physical (r.site t x)) ∧
    Optics.balance (s.physical (r.site t x)) = Rigidity.a₀ r.o t/(3*r.o.e t^2) := by
  rw [h.normal_ratio]
  exact Surge.peak_balance h.1 (Surge.at_peak ha hp).1


end Copy

end
end Tidal.Replica
