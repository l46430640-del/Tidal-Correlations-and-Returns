import Tidal.ClockLimit.Expansion
import Tidal.Returns.Global
import Tidal.Replica.Box
import Tidal.Liouville.Tail

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open Replica Tidal.Frame Turn
variable {r : Reference} {o : Orbit} {κ c θ : ℝ}

theorem crossing (hc : Copy s r t x) (hz : r.o.s t = 0) :
    r.units s < 2 * r.o.R t ^ 2 * s.theta (r.site t x) := by
  have ht := hc.1
  have hu := r.positive s
  have hr := r.o.rpos ht
  have hh := r.o.hpos ht
  have hf := sqrt_pos.mpr (r.o.φpos ht)
  have hl : √(r.o.φ t) ≤ r.o.h t := by
    apply (sqrt_le_iff).mpr
    have he : 0 ≤ r.o.e t := by unfold Turn.Orbit.e; positivity
    exact ⟨hh.le,by linarith only [he,r.o.constraint ht,sq_nonneg (2*r.o.n t-r.o.h t)]⟩
  have hv := (lt_div_iff₀ (Reference.omega_pos (r := r) (x := x) s ht)).mp hc.bounds.1
  change 1/2*(r.o.h t/r.ell t x*r.units s) < s.theta (r.site t x) at hv
  have he : r.ell t x = r.o.R t ^ 2 * √(r.o.φ t) := by
    simp [Reference.ell,lapse,Tidal.Frame.root,cone,hz]
  rw [he] at hv
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hv (by positivity : 0 < 2*r.o.R t^2))
  field_simp
  exact hl

theorem radial (h : Returns.Initial s o κ c θ) : Focuses s := by
  intro k hk
  let r := Returns.base o κ c θ
  have hv : Tendsto (fun t => 2*r.o.R t^2*k) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      (((Liouville.vanishes_R r.o).pow 2).const_mul (2:ℝ)).mul_const k
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_ge_atTop r.o.a).and
    ((r.late.eventually (eventually_ge_atTop s.A)).and (hv.eventually (gt_mem_nhds (r.positive s)))))
  obtain ⟨t,ht,hz⟩ := r.o.zero_later (ha a le_rfl).1
  obtain ⟨ho,he,hb⟩ := ha t ht.le
  refine ⟨r.clock t,he,fun x _ => ?_⟩
  have hc : Copy s r t x := (Returns.represents h.radial).copy ho
    (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩)
  exact lt_of_mul_lt_mul_left (hb.trans (crossing hc hz)) (by positivity)

end
end Tidal.ClockLimit
