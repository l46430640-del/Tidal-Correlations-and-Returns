import Tidal.AtRest.Sheet

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
variable (h : Radial s r)
include h

theorem range : Set.range (curve s r) = {q | residual s 0 q = 0} := by
  ext q
  have he : q ∈ Set.range (curve s r) ↔
      plane s r q ∈ Set.range (Still.launch r.o (mark r 0)) := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨r.angle x,(Homeomorph.apply_symm_apply (plane s r) _).symm⟩
    rintro ⟨z,hz⟩
    exact ⟨r.label z,by rw [curve,r.angle_label,hz,Homeomorph.symm_apply_apply]⟩
  rw [he,Still.range h.zero (charges r).1 (charges r).2]
  change Tendsto (fun t => path s r 0 q t 1) atTop (𝓝 0) ↔ residual s 0 q = 0
  have hl := (h.settles 0 q).2
  constructor
  · intro hh
    exact (mul_eq_zero.mp (tendsto_nhds_unique hl hh)).resolve_left (scale_pos s r).ne'
  intro hh
  rwa [hh,mul_zero] at hl

theorem specification (x : ℝ) :
    residual s 0 (curve s r x) = 0 ∧ endPlane s 0 (curve s r x) = Still.target x := by
  have hl := (forward h).tendsto_at x
  have hh : curve s r x ∈ Set.range (curve s r) := mem_range_self x
  rw [range h] at hh
  exact ⟨hh,hl.limUnder_eq⟩

theorem actual (hr : residual s 0 q = 0) :
    curve s r (endPlane s 0 q 0) = q := by
  obtain ⟨x,hx⟩ := show q ∈ Set.range (curve s r) by rwa [range h]
  rw [← hx,(specification h x).2]
  rfl

theorem arrives (hr : residual s 0 q = 0) :
    Tendsto (fun T => evolve s 0 T q) atTop (𝓝 (endPlane s 0 q)) ∧ endPlane s 0 q 1 = 0 := by
  obtain ⟨x,rfl⟩ := show q ∈ Set.range (curve s r) by rwa [range h]
  rw [(specification h x).2]
  exact ⟨(forward h).tendsto_at x,rfl⟩

theorem pair (hr : residual s 0 q = 0) :
    Tendsto (path s r 0 q) atTop (𝓝 (Still.target (r.angle (endPlane s 0 q 0)))) := by
  have he := congrArg (plane s r) (actual h hr)
  rw [curve,Homeomorph.apply_symm_apply] at he
  exact (Still.launch_iff h.zero (charges r).1 (charges r).2).mp he

theorem pinned (hr : residual s 0 q = 0)
    (hp : sin (r.angle (endPlane s 0 q 0)) = 0) (hT : s.A ≤ T) :
    track s 0 q T = endPlane s 0 q 0 ∧ kinetic s 0 q T = 0 := by
  have hb := h.nonneg T
  have hv := Still.pinned (h.flight 0 q) (pair h hr) (charges r).1 (charges r).2 rfl hp hb
  have hm := h.normalized hb 0 q
  rw [h.earlier hT,hv] at hm
  exact ⟨r.angle_order.injective hm.1.symm,
    (mul_eq_zero.mp hm.2.symm).resolve_left (scale_pos s r).ne'⟩

end
end Tidal.AtRest
