import Tidal.Scattering.Estimate

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! The sign and size of the residual impulse, including the resonant line
k = Q₀ m where the leading kick vanishes. -/

variable {o : Orbit} {c t : ℝ}

def offset (o : Orbit) (c : ℝ) := c-2*o.h o.a

namespace FinalGauge
variable (g : FinalGauge o c)

def memory (t x : ℝ) := A₁ o c t x-g.first x-2*o.n t*offset o c

theorem memory_end (x : ℝ) : Tendsto (fun t => g.memory t x) atTop (𝓝 0) := by
  have ht := (g.tends fun _ => x).sub (((lapse_limit o).const_mul 2).mul_const (offset o c))
  rw [mul_zero,zero_mul,sub_zero] at ht
  exact ht

theorem dmemory (ht : o.a ≤ t) (x : ℝ) :
    HasDerivAt (fun u => g.memory u x) (-(2*o.h t-o.p t*cos x)*o.φ t) t := by
  convert! ((dA₁ ht c x).sub_const (g.first x)).sub
    ((((o.flow _ ht).hn).const_mul 2).mul_const (offset o c)) using 1
  unfold shear offset
  ring

theorem mean_identity (ht : o.a ≤ t) : g.memory t (π/2) = impulseMean o t := by
  have he := (g.memory_end (π/2)).sub (mean_zero o)
  rw [sub_zero] at he
  have hi : |g.memory t (π/2)-impulseMean o t-0| ≤ 0 := by
    apply future_bound (g := fun _ => 0) he (.of_forall fun _ => le_rfl)
    intro u hu
    have hv := ht.trans hu
    refine ⟨_,_,(g.dmemory hv _).sub (dmean hv),hasDerivAt_const u _,?_⟩
    rw [cos_pi_div_two,mul_zero,sub_zero,neg_mul,sub_self,abs_zero,neg_zero]
  rw [sub_zero,abs_nonpos_iff,sub_eq_zero] at hi
  exact hi

theorem identity (ht : o.a ≤ t) (x : ℝ) :
    g.memory t x = impulseMean o t+(waveA o t-g.wave)*cos x := by
  rw [← g.mean_identity ht]
  unfold memory A₁ first
  rw [cos_pi_div_two]
  ring

theorem relative (ht : o.a ≤ t) (x : ℝ) :
    impulseMean o t/2 ≤ g.memory t x ∧ g.memory t x ≤ 3/2*impulseMean o t := by
  have hh : |(waveA o t-g.wave)*cos x| ≤ impulseMean o t/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans (g.wave_bound ht)
  rw [g.identity ht]
  exact ⟨by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩

theorem memory_bounds (ht : o.a ≤ t) (x : ℝ) :
    2*o.n t^2 ≤ g.memory t x ∧ g.memory t x ≤ 6*o.n t*o.h t := by
  obtain ⟨hl,hu⟩ := g.relative ht x
  exact ⟨by linarith only [hl,(mean_bounds ht).1],by linarith only [hu,(mean_bounds ht).2]⟩

theorem kick {m k : ℝ} {p : ℝ → Plane} (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧ ∀ t ≥ 0,
      |p t 1-r-2*o.n t*(k-offset o c*m)+m*g.memory t (p t 0)| ≤ gain m*(o.R t*o.h t) := by
  obtain ⟨r,hr,he⟩ := g.settles hp
  refine ⟨r,hr,fun s hs => ?_⟩
  convert! he s hs using 2
  unfold transverse memory A₂
  ring

include g in
/-- A reading at the current time, independent of the values of
both connection potentials at the singularity. -/
theorem local_error {m k : ℝ} {p : ℝ → Plane} (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧ ∀ t ≥ 0,
      |p t 1-r-2*o.n t*(k-offset o c*m)+m*impulseMean o t| ≤
        gain m*(o.R t*o.h t)+|m| *|cos (p t 0)| *o.n t*√(4*o.n t^2+2*o.φ t) := by
  obtain ⟨r,hr,he⟩ := g.kick hp
  refine ⟨r,hr,fun t ht => ?_⟩
  have hv := hp.zero.le.trans ht
  have hn := o.npos hv
  have hd := o.φpos hv
  have hh := he t ht
  rw [g.identity hv] at hh
  have hw : |waveA o t-g.wave| ≤ o.n t*√(4*o.n t^2+2*o.φ t) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt (by positivity)]
    exact g.wave_square hv
  have hb := mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg m) (abs_nonneg (cos (p t 0))))
  rw [← abs_mul,← abs_mul] at hb
  rw [← abs_mul]
  rw [abs_le] at hb hh ⊢
  constructor <;> linarith only [hb,hh]

end FinalGauge

theorem correction {m k : ℝ} {p : ℝ → Plane} (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧ ∀ t ≥ 0,
      |p t 1-r-2*o.n t*(k-offset o c*m)| ≤ (gain m*o.R t + 6*|m| *o.n t)*o.h t := by
  obtain ⟨g⟩ := exists_gauge hp.zero c
  obtain ⟨r,hr,he⟩ := g.kick hp
  refine ⟨r,hr,fun t ht => ?_⟩
  have hv := hp.zero.le.trans ht
  obtain ⟨hl,hu⟩ := g.memory_bounds hv (p t 0)
  have hh := mul_le_mul_of_nonneg_left hu (abs_nonneg m)
  rw [← abs_of_nonneg ((by positivity : 0 ≤ 2*o.n t^2).trans hl),← abs_mul] at hh
  have hh' := he t ht
  rw [abs_le] at hh hh' ⊢
  constructor <;> linarith only [hh,hh']

end
end Tidal.Scattering
