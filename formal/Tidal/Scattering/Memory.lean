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

theorem profile_le (ht : o.a ≤ t) (x : ℝ) :
    3/2*o.n t ≤ 2*o.h t-o.p t*cos x ∧ 2*o.h t-o.p t*cos x ≤ 3*o.h t := by
  have hu : |o.p t*cos x| ≤ |o.p t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  constructor
  · apply le_of_mul_le_mul_left _ (o.npos ht)
    have he := o.constraint ht
    unfold Orbit.e at he
    linarith only [he,sq_nonneg (|o.p t|-o.n t),sq_abs (o.p t),sq_nonneg (o.j t),o.φpos ht,
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (o.npos ht).le]
  linarith only [(neg_le_abs _).trans hu,o.p_lt ht]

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

theorem memory_bounds (ht : o.a ≤ t) (x : ℝ) :
    3/2*o.n t^2 ≤ g.memory t x ∧ g.memory t x ≤ 6*o.n t*o.h t := by
  have hl := ((lapse_limit o).pow 2).const_mul (3/2)
  have hh := ((lapse_limit o).const_mul 6).mul o.h_zero
  norm_num at hl hh
  constructor
  · have he : ∀ u ≥ t, g.memory u x-g.memory t x ≤ 3/2*o.n u^2-3/2*o.n t^2 := by
      intro u hu
      apply deriv_compare (f := fun v => g.memory v x) (g := fun v => 3/2*o.n v^2) hu
      intro v hv
      have hs := ht.trans hv.1
      refine ⟨_,_,g.dmemory hs x,(((o.flow _ hs).hn).pow 2).const_mul (3/2),?_⟩
      norm_num
      linarith only [mul_le_mul_of_nonneg_right (profile_le hs x).1 (o.φpos hs).le]
    simpa using le_of_tendsto_of_tendsto ((g.memory_end x).sub_const _) (hl.sub_const _)
      ((eventually_ge_atTop t).mono he)
  have he : ∀ u ≥ t, 6*o.n u*o.h u-6*o.n t*o.h t ≤ g.memory u x-g.memory t x := by
    intro u hu
    apply deriv_compare (f := fun v => 6*o.n v*o.h v) (g := fun v => g.memory v x) hu
    intro v hv
    have hs := ht.trans hv.1
    refine ⟨_,_,(((o.flow _ hs).hn).const_mul 6).mul (o.dh hs),g.dmemory hs x,?_⟩
    linarith only [mul_le_mul_of_nonneg_right (profile_le hs x).2 (o.φpos hs).le,
      mul_nonneg (o.npos hs).le (sq_nonneg (o.j v))]
  simpa using le_of_tendsto_of_tendsto (hh.sub_const _) ((g.memory_end x).sub_const _)
    ((eventually_ge_atTop t).mono he)

theorem kick {m k : ℝ} {p : ℝ → Plane} (hp : Flight o (mark o c m k) p) :
    ∃ r, Tendsto (fun t => p t 1) atTop (𝓝 r) ∧ ∀ t ≥ 0,
      |p t 1-r-2*o.n t*(k-offset o c*m)+m*g.memory t (p t 0)| ≤ gain m*(o.R t*o.h t) := by
  obtain ⟨r,hr,he⟩ := g.settles hp
  refine ⟨r,hr,fun s hs => ?_⟩
  convert! he s hs using 2
  unfold transverse memory A₂
  ring

end FinalGauge

end
end Tidal.Scattering
