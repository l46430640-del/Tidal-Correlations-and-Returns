import Tidal.Optical.Arrive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

def strip (B : ℝ) := {z : Scattering.Space | |z.1.1 0| ≤ B}

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {l : ℝ}

namespace Travel
variable (h : Travel o l)
include h

theorem bearing (c : ℝ) (z : Launch) (ht : 0 ≤ t) :
    |angle o c z t-limitMap o (polar o c) z 0| ≤ l-horizon o t := by
  have hp := flies h.zero (marks o c z) z.2
  have he := tendsto_pi_nhds.mp (h.arrives (marks o c z) z.2) 0
  have hv := (h.angle_limit hp).2 t ht
  rw [he.limUnder_eq] at hv
  exact hv

theorem canonical_bound (g : FinalGauge o c) (ht : 0 ≤ t) (z : Space) :
    |(phase o c z t).1.2 1 - (land g z).1.2 1| ≤
      |z.1.1 0*g.wave| *(l-horizon o t)+gain (z.1.1 0)*(o.R t*o.h t) := by
  have hd := g.expansion h.zero (h.ends g z) t ht
  have he := (abs_cos_sub_cos_le _ _).trans (h.bearing c z.1 ht)
  have hi := mul_le_mul_of_nonneg_left he (abs_nonneg (z.1.1 0*g.wave))
  rw [← abs_mul] at hi
  let u := z.1.1 0*g.wave*(cos (angle o c z.1 t)-cos (limitMap o (polar o c) z.1 0))
  exact (abs_sub_le _ ((land g z).1.2 1+u) _).trans (by
    rw [show (phase o c z t).1.2 1-((land g z).1.2 1+u) =
      (phase o c z t).1.2 1-(land g z).1.2 1-u by ring,add_sub_cancel_left,add_comm]
    exact add_le_add hi hd)

theorem uniform_strip (g : FinalGauge o c) (B : ℝ) :
    TendstoUniformlyOn (fun t z => phase o c z t) (land g) atTop (strip B) := by
  have ht := h.limit.const_sub l
  rw [sub_self] at ht
  have hx := ht.const_mul (firstBound o c)
  have hy := ht.const_mul (secondBound o)
  have hp := (ht.const_mul (B*|g.wave|)).add (((vanishes_R o).mul o.h_zero).const_mul (gain B))
  simp only [mul_zero,add_zero] at hx hy hp
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually_lt_const he,hx.eventually_lt_const he,
    hy.eventually_lt_const he,hp.eventually_lt_const he] with t hs h₀ h₁ h₂ h₃ z hz
  have hu := h.zero.le.trans hs
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  refine ⟨⟨by change dist z.1.1 z.1.1 < _; rwa [dist_self], (dist_pi_lt_iff he).mpr ?_⟩,
    (dist_pi_lt_iff he).mpr ?_⟩
  · intro i; rw [Real.dist_eq]
    fin_cases i
    · exact (h.bearing c z.1 hs).trans_lt h₀
    refine (h.canonical_bound g hs z).trans_lt (lt_of_le_of_lt ?_ h₃)
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (h.left hs).le
    have hl : gain (z.1.1 0) ≤ gain B := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (show |z.1.1 0| ≤ B from hz) 2
      rw [sq_abs] at hh
      unfold Scattering.gain
      gcongr
    exact mul_le_mul_of_nonneg_right hl (mul_pos (o.rpos hu) (o.hpos hu)).le
  obtain ⟨ex,ey⟩ := (h.translations c z.1).2.2 t hs
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · change |z.2 0+X _ _ _ _ t-(z.2 0+shift o c z.1 0)| < _
    rw [add_sub_add_left_eq_sub]
    exact ex.trans_lt h₁
  change |z.2 1+Y _ _ _ t-(z.2 1+shift o c z.1 1)| < _
  rw [add_sub_add_left_eq_sub]
  exact ey.trans_lt h₂

end Travel

end
end Tidal.Optical
