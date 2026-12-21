import Tidal.Optical.Arrive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

namespace Travel
variable (h : Travel o l)
include h

theorem uniform (a : Mark) : Uniform a (State.chart o 0) (endpoint o a) := by
  let c := a.c+2*o.h o.a
  have ha : mark o c a.m a.k = a := by simp [c,mark]
  obtain ⟨g⟩ := exists_gauge h.zero c
  have he := h.limit.const_sub l
  rw [sub_self] at he
  have hb := ((((vanishes_R o).mul o.h_zero).const_mul (gain a.m)).add
    ((((lapse_limit o).const_mul 2).mul_const |a.k-offset o c*a.m|))).add
    ((((lapse_limit o).const_mul 6).mul o.h_zero).const_mul |a.m|)
  simp only [mul_zero,zero_mul,add_zero] at hb
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0:ℝ),he.eventually_lt_const hε,hb.eventually_lt_const hε]
    with s hs h₁ h₂ q
  have hu := h.zero.le.trans hs
  have hp := flies h.zero a q
  have hl := h.arrives a q
  rw [dist_comm,dist_pi_lt_iff hε]
  intro i; rw [Real.dist_eq]
  fin_cases i
  · have hx := (h.angle_limit hp).2 s hs
    rw [(tendsto_pi_nhds.mp hl 0).limUnder_eq] at hx
    exact hx.trans_lt h₁
  have hv : Flight o (mark o c a.m a.k) (path o a q) := ha.symm ▸ hp
  obtain ⟨r,hr,hd⟩ := g.kick hv
  have hy := hd s hs
  rw [tendsto_nhds_unique hr (tendsto_pi_nhds.mp hl 1)] at hy
  obtain ⟨h₃,h₄⟩ := g.memory_bounds hu (path o a q s 0)
  have hm : |a.m*g.memory s (path o a q s 0)| ≤ |a.m| *(6*o.n s*o.h s) := by
    rw [abs_mul,abs_of_nonneg ((by positivity : 0 ≤ 2*o.n s^2).trans h₃)]
    exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
  have hk := le_refl |2*o.n s*(a.k-offset o c*a.m)|
  conv_rhs at hk => rw [abs_mul,abs_of_pos (mul_pos two_pos (o.npos hu))]
  change |path o a q s 1-endpoint o a q 1| < ε
  rw [abs_lt]
  constructor <;> linarith only [h₂,(abs_le.mp hy).1,(abs_le.mp hy).2,(abs_le.mp hm).1,
    (abs_le.mp hm).2,(abs_le.mp hk).1,(abs_le.mp hk).2]

theorem area (a : Mark) : MeasurePreserving (endpoint o a) volume volume :=
  (h.uniform a).preserves_area

theorem generic (a : Mark) :
    ∀ᵐ v ∂volume, endpoint o a v 1 ≠ 0 ∧ sin (endpoint o a v 0) ≠ 0 := by
  have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hs : ∀ᵐ y : ℝ ∂volume, sin y ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ ((countable_range (fun n : ℤ => n*π)).measure_zero volume)
    intro y hy
    exact sin_eq_zero_iff.mp (not_not.mp hy)
  exact (limit_ae a (State.chart o 0) (h.arrives a) 1 hz).and
    (limit_ae a (State.chart o 0) (h.arrives a) 0 hs)

end Travel

end
end Tidal.Optical
