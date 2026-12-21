import Tidal.Scattering.FinalGauge

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

namespace FinalGauge
variable {o : Orbit} {c m k t u : ℝ} {p : ℝ → Plane} (g : FinalGauge o c)

/-- Canonical transverse momentum in the gauge with zero terminal connection.
This formula also defines the momentum on the cover when the shear has holonomy. -/
def transverse (m k : ℝ) (p : ℝ → Plane) (t : ℝ) :=
  p t 1+(A₁ o c t (p t 0)-g.first (p t 0))*m+(A₂ o t-2*o.n o.a)*k

theorem canonical (m k : ℝ) (p : ℝ → Plane) (t : ℝ) :
    g.transverse m k p t = piAt o c m k p t-g.first (p t 0)*m-2*o.n o.a*k := by
  unfold transverse piAt
  ring

theorem derivative (hp : Flight o (mark o c m k) p) (ht : 0 ≤ t) :
    ∃ v, HasDerivAt (g.transverse m k p) v t ∧
      |v| ≤ gain m*o.R t*(o.n t*o.h t) := by
  have hs := hp.zero.le.trans ht
  let a := mark o c m k
  let b := back o t
  let x := p t 0
  let ρ := p t 1
  refine ⟨o.R t*(b.force a x ρ-m*(waveA o t-g.wave)*sin x*(ρ/b.W a x ρ)),?_,?_⟩
  · convert! ((hp.momentum ht).add ((g.moving hs (hp.angular ht)).mul_const m)).add
      (((dA₂ hs).sub_const (2*o.n o.a)).mul_const k) using 1
    simp only [b,a,x,ρ,Sky.L,Particle.shear_eq]
    simp only [mark]
    ring
  rw [abs_mul,abs_of_pos (o.rpos hs),mul_comm (gain m),mul_assoc (o.R t) (gain m)]
  exact mul_le_mul_of_nonneg_left (impulse hs a x ρ (g.wave_square hs)) (o.rpos hs).le

theorem drift (hp : Flight o (mark o c m k) p) (ht : 0 ≤ t) (hu : t ≤ u) :
    |g.transverse m k p t-g.transverse m k p u| ≤
      gain m*(o.R t*o.h t)-gain m*(o.R u*o.h u) := by
  apply variation (g := fun s => gain m*(o.R s*o.h s)) hu
  intro s hs
  have hl := ht.trans hs.1
  have hv := hp.zero.le.trans hl
  obtain ⟨v,hd,he⟩ := g.derivative hp hl
  refine ⟨_,_,hd,(((o.flow _ hv).hR.mul (o.dh hv)).const_mul (gain m)),he.trans ?_⟩
  linarith only [mul_nonneg (mul_pos (show 0 < gain m by unfold gain; positivity)
    (o.rpos hv)).le (sq_nonneg (o.j s))]

theorem settles (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧
      ∀ t ≥ 0, |g.transverse m k p t-r| ≤ gain m*(o.R t*o.h t) := by
  have hl := ((vanishes_R o).mul o.h_zero).const_mul (gain m)
  rw [mul_zero,mul_zero] at hl
  obtain ⟨r,hr,he⟩ := convergence hl fun _ ht _ hu => g.drift hp ht hu
  have ht := (((lapse_limit o).const_sub (o.n o.a)).const_mul 2).sub_const (2*o.n o.a)
  rw [sub_zero,sub_self] at ht
  have hx := (hr.sub ((g.tends fun t => p t 0).mul_const m)).sub (ht.mul_const k)
  rw [zero_mul,zero_mul,sub_zero,sub_zero] at hx
  exact ⟨r,hx.congr fun t => by simp only [transverse,A₂]; ring,he⟩

end FinalGauge

end
end Tidal.Scattering
