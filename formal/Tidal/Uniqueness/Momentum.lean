import Tidal.Uniqueness.Separated

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Uniqueness
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

open Scattering
variable {d b ε : ℝ}

/-- A quantitative lower bound even when the order-n correction cancels.
It only needs light speed bounded in square-root area time. -/
theorem momentum_lower (h : Light o C) (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (ha : a.m ≠ 0 ∨ a.k ≠ 0 ∨ q 1 ≠ 0) :
    ∃ d > (0:ℝ), ∀ᶠ t in atTop, d*o.n t^2 ≤ |p t 1| := by
  by_cases hz : q 1 = 0
  case neg =>
    have hx := ((lapse_limit o).pow 2).eventually_lt (tendsto_pi_nhds.mp hp' 1).abs
      (by simpa using abs_pos.mpr hz)
    exact ⟨1,one_pos,hx.mono fun t ht => by rw [one_mul]; exact ht.le⟩
  obtain ⟨g⟩ := exists_gauge hp.zero (startGauge o a)
  by_cases hd : a.k-a.c*a.m = 0
  · have hm : 0 < |a.m| := abs_pos.mpr (by
      intro hm
      simp [hm] at hd
      simp [hm,hd,hz] at ha)
    refine ⟨|a.m|,hm,?_⟩
    filter_upwards [h.negligible (gain a.m) (half_pos hm),eventually_ge_atTop (0:ℝ)]
      with t he ht
    have hx := hp.zero.le.trans ht
    have hk := (kick_at g hp hp' ht).trans he
    simp only [hd,hz,sub_zero,mul_zero] at hk
    have hl := (g.memory_bounds hx (p t 0)).1
    have hu := abs_sub (p t 1+a.m*g.memory t (p t 0)) (p t 1)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ((by positivity : (0:ℝ) ≤ 2*o.n t^2).trans hl)] at hu
    linarith only [hu,hk,mul_le_mul_of_nonneg_left hl hm.le,mul_nonneg hm.le (sq_nonneg (o.n t))]
  have hd' := abs_pos.mpr hd
  have hh := (o.h_zero.const_mul (1+6*|a.m|)).eventually_le_const
    (by rw [mul_zero]; exact hd')
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hh,h.negligible (gain a.m) one_pos,eventually_ge_atTop (0:ℝ)] with t hh' he ht
  have hx := hp.zero.le.trans ht
  have hk := (kick_at g hp hp' ht).trans he
  rw [hz,sub_zero] at hk
  obtain ⟨hl,hr⟩ := g.memory_bounds hx (p t 0)
  have hm := abs_sub (p t 1+a.m*g.memory t (p t 0))
    (p t 1-2*o.n t*(a.k-a.c*a.m)+a.m*g.memory t (p t 0))
  rw [add_sub_add_right_eq_sub,sub_sub_cancel,abs_mul,abs_of_pos (mul_pos two_pos (o.npos hx))] at hm
  have hb := abs_add_le (p t 1) (a.m*g.memory t (p t 0))
  rw [abs_mul,abs_of_nonneg ((by positivity : (0:ℝ) ≤ 2*o.n t^2).trans hl)] at hb
  linarith only [hk,hm,hb,mul_le_mul_of_nonneg_left hr (abs_nonneg a.m),
    mul_le_mul_of_nonneg_left hh' (o.npos hx).le,
    mul_le_mul_of_nonneg_left (o.n_lt hx).le (o.npos hx).le,
    mul_nonneg (abs_nonneg a.m) (mul_pos (o.npos hx) (o.hpos hx)).le]

def Away (o : Orbit) (a : Mark) (p : ℝ → Plane) :=
  ∃ U ≥ (1:ℝ), ∀ᶠ t in atTop, 1 ≤ U*o.T t^4*packet o a p t

theorem polynomial (h : Tail o C) (hp : Flight o a p) (hp' : Arrives o a p q)
    (ha : a.m ≠ 0 ∨ a.k ≠ 0 ∨ q 1 ≠ 0) : Away o a p := by
  obtain ⟨d,hd,hl⟩ := momentum_lower (light_of_tail h) hp hp'.tends ha
  refine ⟨max 1 (1/d),le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop o.a,hl] with t ht h1
  have he : o.n t^2 ≤ max 1 (1/d)*packet o a p t := by
    have hw : 0 < packet o a p t := W_pos _ _ _ (back_good ht)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hw.le)
    rw [one_div,le_inv_mul_iff₀ hd]
    exact h1.trans (rho_lt a (p t 0) _ (back_good ht)).le
  linarith only [one_le_pow₀ (h.coarse _ ht) (n := 2),
    mul_le_mul_of_nonneg_right he (show 0 ≤ o.T t^4 by positivity)]

end
end Tidal.Uniqueness
