import Tidal.Still.End
import Tidal.Mild.Subexponential
import Tidal.Optical.Travel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mild
noncomputable section
open scoped NNReal

open Real Turn
open scoped Classical
variable {o : Orbit} {t u ε x κ : ℝ}

open Particle Particle.Sky Liouville Uniqueness
variable {a : Mark} {p r : ℝ → Plane} {q : Plane} {C : ℝ}

/-- Vanishing transverse speed of light in area time. -/
def Quiet (o : Orbit) := ∀ K : ℝ, ∀ᶠ t in atTop, K*o.R t ≤ o.n t

theorem quiet {l : ℝ} (h : Optical.Travel o l) : Quiet o := by
  intro K
  have he := (h.limit.const_sub l).const_mul |K|
  rw [sub_self,mul_zero] at he
  filter_upwards [he.eventually_le_const zero_lt_one,eventually_ge_atTop 0] with t ht hv
  have hu := h.zero.le.trans hv
  linarith only [mul_le_mul_of_nonneg_left (Scattering.area_bound h.zero h.limit hv) (abs_nonneg K),
    mul_le_mul_of_nonneg_right (le_abs_self K) (o.rpos hu).le,
    mul_le_mul_of_nonneg_left ht (o.npos hu).le]

def decay (o : Orbit) (t : ℝ) := exp (-(7/16)*o.T t)

theorem envelope (o : Orbit) :
    ∀ᶠ t in atTop, o.R t/o.h t ≤ decay o t^2 ∧ decay o t ≤ 1 := by
  filter_upwards [lower o (by norm_num : (0:ℝ)<1/8),
    o.T_atTop.eventually (eventually_ge_atTop 0),eventually_ge_atTop o.a] with t ht hs hu
  unfold decay
  constructor
  · rw [div_le_iff₀ (o.hpos hu),← o.area_eq hu]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    rw [sq,← exp_add,← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  exact exp_le_one_iff.mpr (by linarith only [hs])

theorem rest (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) :
    ∀ᶠ t in atTop, |vertical o p t| ≤ 4*decay o t := by
  filter_upwards [envelope o,eventually_ge_atTop (0:ℝ)] with t he ht
  apply (Still.rest hp hm hk hp' hz ht).trans
  exact mul_le_mul_of_nonneg_left (he.1.trans (pow_le_of_le_one (exp_pos _).le he.2
    (by decide : 2 ≠ 0))) (by norm_num)

theorem angle (h : Quiet o) (hp : Flight o a p) (hp' : Tendsto p atTop (𝓝 q))
    (hm : a.m = 0) (hk : a.k = 0) (hz : q 1 = 0) :
    ∀ᶠ t in atTop, |p t 0-q 0| ≤ 64*decay o t := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((h 1).and ((envelope o).and (eventually_ge_atTop (0:ℝ))))
  have hg : ∀ᶠ u in atTop, 0 ≤ 64*decay o u :=
    .of_forall fun u => mul_nonneg (by norm_num) (exp_pos _).le
  filter_upwards [eventually_ge_atTop s] with t ht
  apply future_bound (tendsto_pi_nhds.mp hp' 0) hg
  intro u hu
  obtain ⟨hr,he,hs'⟩ := hs u (ht.trans hu)
  rw [one_mul] at hr
  have hv := hp.zero.le.trans hs'
  have hd : HasDerivAt (decay o) (decay o u * (-(7/16)*o.n u)) u :=
    ((o.dT hv).const_mul _).exp
  refine ⟨_,_,(Uniqueness.flow hp hm hk hs').1,hd.const_mul 64,?_⟩
  have hh := speed_sq hv hr (Still.rest hp hm hk hp' hz hs') (p u 0)
  have hpos : 0 < decay o u := exp_pos _
  have hn := o.npos hv
  rw [← sq_le_sq₀ (abs_nonneg _) (by linarith only [mul_pos hpos hn] :
    0 ≤ -(64*(decay o u * (-(7/16)*o.n u)))),sq_abs]
  linarith only [hh,mul_le_mul_of_nonneg_right he.1 (sq_nonneg (o.n u)),
    mul_nonneg (sq_nonneg (decay o u)) (sq_nonneg (o.n u))]

end
end Tidal.Mild
