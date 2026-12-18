import Tidal.Zoom.Chart

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

namespace Chart
variable (d : Chart) {u : ℝ} (x : ℝ)

theorem dfield (hu : u ∈ d.domain) :
    Differentiates (fun t => d.field t x) (d.field u x).flow u := by
  have hg := Frame.temporal (d.active hu) (d.angle x)
  have ha := d.dc u
  constructor
  · convert! (hg.n.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! (hg.H.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! (hg.D.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! (hg.P.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! (hg.J.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! (hg.C.comp u ha).div_const d.H using 1
    simp only [field,Polar.flow]; ring
  · convert! hg.h.comp u ha using 1
    simp only [field,Polar.flow]; ring
  · convert! hg.ζ.comp u ha using 1
    simp only [field,Polar.flow]; ring

theorem drho (hu : u ∈ d.domain) :
    HasDerivAt d.rho ((d.field u x).n*d.rho u) u := by
  have h := d.active hu
  have hr := d.o.rpos h
  convert! (hasDerivAt_const u d.R).div
    (((d.o.flow _ h).hR).comp u (d.dc u)) hr.ne' using 1
  simp only [field,pose,rho,Function.comp_apply]
  field_simp
  ring

theorem dwave (hu : u ∈ d.domain) :
    HasDerivAt (waveA d.o) (d.o.p (d.clock u)*d.o.φ (d.clock u)) (d.clock u) := by
  have hp : ContinuousOn d.o.p (Ici d.o.a) :=
    fun _ h => (d.o.flow _ h).hp.continuousAt.continuousWithinAt
  have hφ : ContinuousOn d.o.φ (Ici d.o.a) :=
    fun _ h => (d.o.flow _ h).hφ.continuousAt.continuousWithinAt
  exact primitive_deriv (hp.mul hφ) (d.active hu)

theorem ddrift (ht : d.o.a ≤ d.t) (hu : u ∈ d.domain) :
    let p := d.field u x
    HasDerivAt d.drift (p.P*p.D-d.drift u*(2*p.n-p.H)) u := by
  have ha := d.active hu
  have hH : 0 < d.H := d.o.hpos ht
  have hp := d.o.φpos ha
  have hd := ((twist_deriv ha).comp u (d.dc u)).const_mul d.H
  have he : 0 < d.H*√(d.o.φ (d.clock u)) := by positivity
  dsimp only
  convert! (((d.dwave hu).comp u (d.dc u)).sub_const (waveA d.o d.t)).div hd he.ne' using 1
  simp only [field,pose,drift,Function.comp_apply]
  field_simp
  linear_combination d.o.p (d.clock u)*sq_sqrt hp.le

theorem dform (hu : u ∈ d.domain) (i j : Axis) :
    HasDerivAt (fun y => d.form y x i j)
      (timeRow (d.field u x).rates (d.form u x i) j) u := by
  have he := time_row (d.active hu) d.c (d.angle x) (d.profile (d.angle x) i) j
  convert! he.comp u (d.dc u) using 1
  cases j <;> simp only [form,timeRow,field,tr,Polar.rates] <;> ring

theorem time (ht : d.o.a ≤ d.t) (hu : u ∈ d.domain) :
    HasDerivAt (fun y => d.chart y x) (law.time (d.chart u x)) u :=
  temporal (p := fun y => d.field y x) (C := fun y => d.form y x)
    (d.dfield x hu) (d.drho x hu) (d.ddrift x ht hu) (d.dform x hu)

end Chart

end
end Tidal.Zoom
