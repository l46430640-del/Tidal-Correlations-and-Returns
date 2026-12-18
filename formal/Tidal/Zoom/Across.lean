import Tidal.Zoom.Time

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff

open Axis

namespace Chart
variable (d : Chart) {u : ℝ} (x : ℝ)

theorem rescale (hu : u ∈ d.domain) {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt (fun s => f (line d.o (d.clock u) (d.angle x) s)) a 0) :
    HasDerivAt (fun y => f (d.angle y)) (a*(d.rho u/d.H)) x := by
  let l := fun y => (y-x)*(d.rho u/d.H)
  have he : l x = 0 := by simp [l]
  have hl : HasDerivAt l (d.rho u/d.H) x := by
    simpa only [one_mul] using! ((hasDerivAt_id' x).sub_const x).mul_const (d.rho u/d.H)
  rw [← he] at hf
  convert! hf.comp x hl using 1
  funext y
  have hp := d.o.rpos (d.active hu)
  dsimp only [Function.comp_apply,line,angle,l,rho]
  congr 1
  field_simp
  ring

theorem xfield (hu : u ∈ d.domain) :
    HasDerivAt (fun y => coords (d.field u y)) (fun i => d.rho u*coords (d.field u x).turn i) x := by
  have ha := across d.o (d.clock u) (d.angle x)
  have hh := d.rescale x hu (f := fun θ => (pose d.o (d.clock u) θ).h) ha.h
  have hz := d.rescale x hu (f := fun θ => (pose d.o (d.clock u) θ).ζ) ha.ζ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [coords,field,Polar.turn,pose] <;>
    first | exact hasDerivAt_const .. | skip
  · convert! hh using 1
    simp only [Polar.turn,Polar.bend,pose]
    ring
  convert! hz using 1
  simp only [Polar.turn,Polar.bend,pose]
  ring

def fixed (u x : ℝ) (v : Frame.Vector) := values d.o d.c (d.clock u) (d.angle x) v

theorem xfixed (hu : u ∈ d.domain) (v : Frame.Vector) (j : Axis) :
    HasDerivAt (fun y => d.fixed u y v j)
      (d.rho u*spaceRow (d.field u x).rates
        (shift d.o (d.clock u) (d.angle x)/d.H) (d.fixed u x v) j) x := by
  have he := d.rescale x hu (f := fun θ => values d.o d.c (d.clock u) θ v j)
    (space_row (d.active hu) d.c (d.angle x) v j)
  convert! he using 1
  cases j <;> simp only [fixed,spaceRow,field,Polar.rates] <;> ring

def delta (u x y : ℝ) (i : Axis) : ℝ :=
  U d.o (d.clock u) (d.angle y) * (A₁ d.o d.c d.t (d.angle x)-A₁ d.o d.c d.t (d.angle y)) *
    (d.profile (d.angle x) i).b

theorem form_shift (u y : ℝ) (i j : Axis) :
    d.form u y i j = d.fixed u y (d.profile (d.angle x) i) j +
      if j = X then d.delta u x y i else 0 := by
  cases i <;> cases j <;> simp [form,fixed,profile,dual,delta,values]
  ring

theorem xdelta (hu : u ∈ d.domain) (i : Axis) :
    HasDerivAt (fun y => d.delta u x y i)
      (U d.o (d.clock u) (d.angle x)*(waveA d.o d.t*sin (d.angle x)*(d.R/d.H))*
        (d.profile (d.angle x) i).b) x := by
  have ha := d.rescale x hu (f := U d.o (d.clock u)) (xu d.o (d.clock u) (d.angle x))
  have hb := (((d.dx x).cos.const_mul (waveA d.o d.t)).const_add (meanA d.o d.c d.t)).const_sub
    (A₁ d.o d.c d.t (d.angle x))
  convert! (ha.mul hb).mul_const (d.profile (d.angle x) i).b using 1
  simp only [A₁]
  ring

theorem cancellation (hu : u ∈ d.domain) :
    let o := d.o
    let θ := d.angle x
    let t := d.clock u
    d.rho u*(shift o t θ/d.H)*base o t θ +
        U o t θ*(waveA o d.t*sin θ*(d.R/d.H)) =
      d.rho u*(-d.drift u*(d.field u x).ζ)*base o t θ := by
  have ht := d.active hu
  have hr := d.o.rpos ht
  have hp := d.o.φpos ht
  have hl := root_pos (d.o.s (d.clock u)) (d.angle x)
  simp only [rho,drift,U,base,Frame.shift,field,pose,spin,← root_sq]
  field_simp
  ring

theorem xform (hu : u ∈ d.domain) (i j : Axis) :
    HasDerivAt (fun y => d.form u y i j)
      (d.rho u*spaceRow (d.field u x).rates
        (-d.drift u*(d.field u x).ζ) (d.form u x i) j) x := by
  have he := d.xfixed x hu (d.profile (d.angle x) i) j
  by_cases hj : j = X
  · subst j
    convert! he.add (d.xdelta x hu i) using 1
    · funext y
      simpa only [if_true,Pi.add_apply] using d.form_shift x u y i X
    simp only [spaceRow,form,fixed,values]
    linear_combination -(d.profile (d.angle x) i).b*d.cancellation x hu
  convert! he using 1
  · funext y
    simpa only [if_neg hj,add_zero] using d.form_shift x u y i j
  cases j <;> first | rfl | exact (hj rfl).elim

theorem solution (ht : d.o.a ≤ d.t) : Solves law d.domain d.chart := by
  refine ⟨d.open_domain,fun _ hu x => d.time x ht hu,?_⟩
  exact fun u hu x => spatial (C := d.form u) (p := d.field u)
    (d.xfield x hu) (d.xform x hu)

end Chart

end
end Tidal.Zoom
