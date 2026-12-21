import Tidal.AtRest.Chart

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
theorem uniform_plane (s : Model) (r : Reference) :
    UniformContinuous (plane s r).symm := by
  change UniformContinuous (extract s r 0)
  apply uniformContinuous_pi.mpr
  intro i
  fin_cases i
  · exact ((Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 0).sub_const r.θ).div_const' (exp r.κ)
  simp only [extract,shift,Pi.zero_apply,zero_mul,add_zero]
  exact (Pi.uniformContinuous_proj (fun _ : Fin 2 => ℝ) 1).div_const' (scale s r)

variable (h : Radial s r)
include h

theorem sends (hT : s.A ≤ T) (x : ℝ) :
    evolve s 0 T (pull s r T x) = Still.target x := by
  apply (plane s r).injective
  rw [conjugate h hT,image,pull,Homeomorph.apply_symm_apply,Still.solve (h.nonneg T)]

theorem reverse (hT : s.A ≤ T) (x : ℝ) (q : Plane) :
    evolve s 0 T q = Still.target x ↔ q = pull s r T x := by
  refine ⟨fun he => ?_,by rintro rfl;exact sends h hT x⟩
  rw [← sends h hT] at he
  apply (plane s r).injective
  apply Particle.sheet_inj (mark r 0) (State.chart r.o 0) (h.nonneg T)
  exact ((conjugate h hT q).symm.trans (congrArg (plane s r) he)).trans (conjugate h hT _)

theorem backward : TendstoUniformly (pull s r) (curve s r) atTop := by
  have hU := (uniform_plane s r).comp_tendstoUniformly
    ((Still.uniform_reverse h.zero (charges r).1 (charges r).2).comp r.angle)
  exact fun S hS => r.time_late.eventually (hU S hS)

theorem forward :
    TendstoUniformly (fun T x => evolve s 0 T (curve s r x)) Still.target atTop := by
  have hU := (uniform_plane s r).comp_tendstoUniformly
    ((Still.uniform h.zero (charges r).1 (charges r).2).comp r.angle)
  intro S hS
  filter_upwards [r.time_late.eventually (hU S hS),eventually_ge_atTop s.A] with T ht hT x
  have hh := ht x
  change ((plane s r).symm (Still.target (r.angle x)),(plane s r).symm
    (Particle.path r.o (mark r 0) (Still.launch r.o (mark r 0) (r.angle x)) (r.time T))) ∈ S at hh
  rw [← image,Homeomorph.symm_apply_apply,
    ← show plane s r (curve s r x) = _ from Homeomorph.apply_symm_apply (plane s r) _,
    ← conjugate h hT,Homeomorph.symm_apply_apply] at hh
  exact hh

end
end Tidal.AtRest
