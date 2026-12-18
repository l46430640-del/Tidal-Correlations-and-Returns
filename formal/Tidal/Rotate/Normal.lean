import Tidal.Rotate.Uniform

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Axis

/-! The incoming parameter at any point is the reciprocal of
the phase evaluated with √E instead of |p|. -/

namespace Chart

def radius (d : Chart) := √(d.o.e d.t)/(2*d.H)
def incoming (d : Chart) := 1/phaseR d.H (√(d.o.e d.t))
def root (d : Chart) := d.incoming*d.radius

variable (d : Chart) (ht : d.o.a ≤ d.t)
include ht

theorem rad : 0 < √(d.o.e d.t) ∧ √(d.o.e d.t) < d.H := by
  have he : 0 < d.o.e d.t :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos (d.o.rpos ht))).mp (d.o.amp_pos ht)
  exact ⟨sqrt_pos.mpr he,(sqrt_lt' (d.o.hpos ht)).mpr (d.o.e_lt ht)⟩

theorem shape : Pencil.Shape d.incoming d.radius d.root (1-d.root) := by
  obtain ⟨hv,hh⟩ := d.rad ht
  obtain ⟨hr,hr',he⟩ := phase_eq hv hh
  have hp := hv.trans hh
  have hl : 1-d.root = phaseR d.H (√(d.o.e d.t))*d.radius := by
    rw [root,incoming,radius]
    field_simp
    linarith only [he]
  refine ⟨(one_lt_div hr).mpr (by simpa using hr'),div_pos hv (by positivity),
    rfl,?_,by ring⟩
  rw [hl,incoming]
  field_simp

theorem axial_sq : axial (d.o.p d.t/d.H) (d.o.j d.t/d.H)^2 = (2*d.radius)^2 := by
  have he : 0 ≤ d.o.e d.t := (sqrt_pos.mp (d.rad ht).1).le
  rw [(fold ..).1,radius,← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero,div_pow,div_pow,div_pow,sq_sqrt he,Orbit.e,
    add_div]

theorem identify {g : Rotation} (h : 1/2 < g.m.N)
    (hp : g.m.P = axial (d.o.p d.t/d.H) (d.o.j d.t/d.H)) : g.m.N = d.root := by
  have he := (d.shape ht).product
  have hv := g.m.vacuum
  rw [hp,d.axial_sq ht] at hv
  have hu : (g.m.N-d.root)*(g.m.N-(1-d.root)) = 0 := by linear_combination he - hv/4
  have hl := (d.shape ht).gaps
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right
    (by linarith only [h,hl.1,hl.2]))

end Chart

structure Exact (d : Chart) (g : Rotation) (h z : ℝ) : Prop where
  axis : g.m.N = d.root
  density : g.n 0 = d.o.n d.t/d.H
  twist : g.D 0 = √(d.o.φ d.t)/d.H
  speed : g.m.P = axial (d.o.p d.t/d.H) (d.o.j d.t/d.H)
  tilt : g.m.h = h
  spin : g.m.z = z
  bound : ‖d.chart 0 0-g.model 0 0‖ ≤ d.gap h z

theorem exact_model {d : Chart} (ht : d.o.a ≤ d.t) {h z : ℝ} (hu : h^2+z^2 = 1) :
    ∃ g, Exact d g h z := by
  obtain ⟨g,hN,hn,hD,hP,hh,hz,hb⟩ := d.normal ht hu
  exact ⟨g,d.identify ht hN hP,hn,hD,hP,hh,hz,hb⟩

end
end Tidal.Zoom
