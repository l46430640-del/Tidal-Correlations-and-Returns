import Tidal.Rotate.Fit

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

namespace Chart
variable (d : Chart) (ht : d.o.a ≤ d.t)

def wall := d.R*cosh (d.o.s d.t)/d.H
def gap (h z : ℝ) :=
  max d.wall (max |tilt (d.o.s d.t) d.θ-h| |spin (d.o.s d.t) d.θ-z|)

include ht

theorem valid :
    let p := d.field 0 0
    p.valid ∧ p.H = 1 ∧ 0 < p.D ∧ |p.J| ≤ d.wall ∧ p.C = d.wall := by
  have hh := d.o.hpos ht
  have hφ := d.o.φpos ht
  have ha := (d.positive ht).2.1
  have hs : |sinh (d.o.s d.t)| ≤ cosh (d.o.s d.t) := by
    apply le_of_sq_le_sq _ (cosh_pos _).le
    rw [sq_abs,cosh_sq]; linarith
  have hv := (pose_valid ht d.θ).2.1
  simp only [pose] at hv
  simp only [field,clock_zero,angle_zero,pose,H,Polar.valid,wall,div_self hh.ne',R]
  refine ⟨⟨div_pos (d.o.npos ht) hh,?_,angle_unit ..⟩,trivial,div_pos (sqrt_pos.mpr hφ) hh,?_,trivial⟩
  · field_simp
    linarith only [hv]
  rw [abs_div,abs_of_pos hh,Orbit.j,abs_mul,abs_of_pos (d.o.rpos ht)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha.le) hh.le

theorem chart_error (g : Rotation) :
    ‖d.chart 0 0-g.model 0 0‖ = ‖coords (d.field 0 0)-coords (g.state 0)‖ := by
  rw [d.center_eq ht,g.start_model]
  simp [center,pack,Prod.norm_def]

theorem normal {h z : ℝ} (hz : h^2+z^2 = 1) :
    ∃ g : Rotation, 1/2 < g.m.N ∧ g.n 0 = d.o.n d.t/d.H ∧ g.D 0 = √(d.o.φ d.t)/d.H ∧
      g.m.P = axial (d.o.p d.t/d.H) (d.o.j d.t/d.H) ∧
      g.m.h = h ∧ g.m.z = z ∧ ‖d.chart 0 0-g.model 0 0‖ ≤ d.gap h z := by
  obtain ⟨hu,hh,hd,hj,hc⟩ := d.valid ht
  obtain ⟨g,hN,hn,hD,hP,hx,hy⟩ := fit hu hh hd hz
  have hb : 0 ≤ d.wall := (abs_nonneg _).trans hj
  have hm : d.wall ≤ d.gap h z := le_max_left _ _
  have ha := hb.trans hm
  have hv : (g.state 0).h = h := g.m.initial.2.2.1.trans hx
  have hw : (g.state 0).ζ = z := g.m.initial.2.2.2.trans hy
  refine ⟨g,hN,?_,?_,?_,hx,hy,?_⟩
  · simpa only [Rotation.state,field,clock_zero,angle_zero,pose] using hn
  · simpa only [Rotation.state,field,clock_zero,angle_zero,pose] using hD
  · simpa only [field,clock_zero,angle_zero,pose] using hP
  rw [d.chart_error ht]
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro i
  fin_cases i <;> simp [coords,hn,hh,hD,hv,hw,hc,ha]
  · change |1-1| ≤ d.gap h z
    simpa using ha
  · change |(d.field 0 0).P-g.m.P| ≤ _
    rw [hP]
    exact (fold ..).2.trans (hj.trans hm)
  · change |(d.field 0 0).J-0| ≤ _
    simpa only [sub_zero] using hj.trans hm
  · change |d.wall-0| ≤ _
    simpa only [sub_zero,abs_of_nonneg hb] using hm
  · simp only [field,pose,clock_zero,angle_zero]
    exact le_trans (le_max_left ..) (le_max_right ..)
  simp only [field,pose,clock_zero,angle_zero]
  exact le_trans (le_max_right ..) (le_max_right ..)

end Chart

end
end Tidal.Zoom
