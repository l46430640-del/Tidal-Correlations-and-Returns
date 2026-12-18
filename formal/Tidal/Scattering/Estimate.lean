import Tidal.Scattering.Drift

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

variable {o : Orbit} {c l : ℝ} {d e : StateAt}

/-- No travel or genericity assumption is needed for the momentum. The error
does not depend on the second Killing momentum or on the transverse boost. -/
theorem momentum_limit (h0 : o.a = 0) (c : ℝ) :
    ∃ g : FinalGauge o c, ∀ (m k : ℝ) (p : ℝ → Plane), Flight o (mark o c m k) p →
      ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧ ∀ t ≥ 0,
        |piAt o c m k p t-g.first (p t 0)*m-2*o.n o.a*k-r| ≤ gain m*(o.R t*o.h t) := by
  obtain ⟨g⟩ := exists_gauge h0 c
  refine ⟨g,fun m k p hp => ?_⟩
  simpa only [g.canonical] using g.settles hp

theorem FinalGauge.expansion (g : FinalGauge o c) (h0 : o.a = 0) (he : Ends o c d e)
    (t : ℝ) (ht : 0 ≤ t) :
    let p := track o c d
    |piAt o c d.m d.k p t-e.s 1-d.m*g.wave*(cos (p t 0)-cos (e.s 0))| ≤
      gain d.m*(o.R t*o.h t) := by
  let p := track o c d
  have hp : Flight o (mark o c d.m d.k) p := flies h0 _ _
  have hx : Tendsto (fun t => p t 0) atTop (𝓝 (e.s 0)) := he.2.2.2.2.1
  have hy : Tendsto (fun t => g.first (p t 0)) atTop (𝓝 (g.first (e.s 0))) :=
    (((continuous_cos.tendsto _).comp hx).const_mul g.wave).const_add g.dc
  have hl := ((he.2.2.2.2.2.sub (hy.mul_const d.m)).sub_const (2*o.n o.a*d.k))
  have hu := ((vanishes_R o).mul o.h_zero).const_mul (gain d.m)
  rw [mul_zero,mul_zero] at hu
  have ha := le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := g.transverse d.m d.k p t) |>.sub hl).abs
    ((tendsto_const_nhds (x := gain d.m*(o.R t*o.h t))).sub hu)
    ((eventually_ge_atTop t).mono fun u hu' => by
      have ht' := g.drift hp ht hu'
      rw [g.canonical d.m d.k p u] at ht'
      exact ht')
  rw [g.canonical,sub_zero] at ha
  unfold first at ha
  convert! ha using 2
  dsimp only [p]
  ring

theorem FinalGauge.at_horizon (g : FinalGauge o c) (h : Terminal o)
    (hl : Tendsto (horizon o) atTop (𝓝 l)) (he : Ends o c d e) (t : ℝ) (ht : 0 ≤ t) :
    |piAt o c d.m d.k (track o c d) t-e.s 1| ≤
      |d.m*g.wave| *(l-horizon o t)+gain d.m*(o.R t*o.h t) := by
  have hp : Flight o (mark o c d.m d.k) (track o c d) := flies h.zero _ _
  have he' := (abs_cos_sub_cos_le _ _).trans (travel_angle h hl hp he.2.2.2.2.1 ht)
  have hi := mul_le_mul_of_nonneg_left he' (abs_nonneg (d.m*g.wave))
  rw [← abs_mul] at hi
  have hx := g.expansion h.zero he t ht
  dsimp only at hx
  rw [abs_le] at hx hi ⊢
  constructor <;> linarith only [hx,hi]

end
end Tidal.Scattering
