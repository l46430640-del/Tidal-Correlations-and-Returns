import Tidal.Replica.Diffeomorphism

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Axis
variable {u v θ M ρ : ℝ}

namespace Reference

def omega (r : Reference) (s : Model) (t x : ℝ) := (r.chart t x).Ω*r.units s
def rescaled (r : Reference) (s : Model) (a t x : ℝ) (i j : Axis) (p : Event) :=
  r.omega s t x^2*s.metric (siteOf (r.position s a t x p))
    (r.basis s a t x p i) (r.basis s a t x p j)

theorem omega_pos (s : Model) (ht : r.o.a ≤ t) : 0 < r.omega s t x :=
  mul_pos ((r.chart t x).positive ht).2.2.2.1 (r.positive _)

theorem metric (ht : r.o.a ≤ t) (p : Event)
    (h : Vertical s r a ((r.chart t x).clock (p O)) (r.label ((r.chart t x).angle (p B))))
    (i j : Axis) :
    r.rescaled s a t x i j p = (r.chart t x).metric i j (p O) (p B) := by
  let d := r.chart t x
  have hg := h.homothety (d.velocity p i) (d.velocity p j)
  rw [angle_label] at hg
  rw [rescaled,omega,mul_pow,mul_assoc,((r.chart t x).pullback ht p i j)]
  exact congrArg ((d.Ω)^2*·) hg

end Reference

theorem Copy.omega (h : Copy s r t x) :
    s.theta (r.site t x)/r.omega s t x = tr (r.polar t x).rates/r.o.h t := by
  have hl : 0 < r.ell t x := lapse_pos h.1 _
  have hu := r.positive s
  have hh := r.o.hpos h.1
  rw [h.expansion]
  change r.units s*(_/r.ell t x)/(r.o.h t/r.ell t x*r.units s) = _
  field_simp

theorem Copy.bounds (h : Copy s r t x) :
    s.theta (r.site t x)/r.omega s t x ∈ Ioo (1/2:ℝ) (3/2) := by
  have hh := r.o.hpos h.1
  have hp := (mul_le_of_le_one_right (abs_nonneg (r.o.p t))
    (tilt_le (r.o.s t) (r.angle x))).trans_lt (r.o.p_lt h.1)
  rw [← abs_mul,abs_lt] at hp
  rw [h.omega,mem_Ioo,lt_div_iff₀ hh,div_lt_iff₀ hh,Reference.polar,pose,Polar.rates,tr]
  constructor <;> linarith only [hp.1,hp.2]

theorem Copy.at_peak (h : Copy s r t x)
    (hz : tilt (r.o.s t) (r.angle x) = 0) :
    s.theta (r.site t x) = r.omega s t x := by
  have he := h.omega
  simp only [Reference.polar,pose,tr,Polar.rates,hz,mul_zero,zero_div,add_zero,
    div_self (r.o.hpos h.1).ne'] at he
  exact (div_eq_one_iff_eq (Reference.omega_pos s h.1).ne').mp he

end
end Tidal.Replica
