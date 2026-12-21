import Tidal.Uniqueness.Travel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Uniqueness
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

variable {o : Orbit} {C t s : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

/-! A bound in square-root area time supplies quantitative error
bounds on typical trajectories and implies finite optical travel. -/

structure Light (o : Orbit) (C : ℝ) : Prop where
  one : 1 ≤ C
  rate : ∀ᶠ t in atTop, exp (-(o.T t/2)) ≤ C*o.n t

theorem root_area (ht : o.a ≤ t) : exp (-(o.T t/2))^2 = o.R t := by
  rw [← o.area_eq ht, sq, ← exp_add]
  congr 1
  ring

theorem light_of_square (hC : 1 ≤ C) (h : ∀ᶠ t in atTop, o.R t ≤ C^2*o.n t^2) :
    Light o C := by
  refine ⟨hC,?_⟩
  filter_upwards [h,eventually_ge_atTop o.a] with t hh ht
  rwa [← sq_le_sq₀ (exp_pos _).le (mul_nonneg (zero_le_one.trans hC) (o.npos ht).le),
    mul_pow,root_area ht]

theorem light_of_speed (ht : o.a ≤ t) (hs : o.R t ≤ o.n t*exp (-(o.T t/2))) :
    exp (-(o.T t/2)) ≤ 1*o.n t := by
  apply le_of_mul_le_mul_right _ (exp_pos (-(o.T t/2)))
  rwa [← sq,root_area ht,one_mul]

theorem light_of_tail (h : Tail o C) : Light o 1 :=
  ⟨le_rfl,(eventually_ge_atTop o.a).mono fun _ ht => light_of_speed ht (h.speed ht)⟩

theorem light_of_coarse (h : ∀ᶠ t in atTop, 1 ≤ o.n t*o.T t^2) : Light o 1 := by
  refine ⟨le_rfl,?_⟩
  filter_upwards [h,eventually_ge_atTop o.a,
    o.T_atTop.eventually (Shadow.dominates (by norm_num : (0:ℝ)<1/2) 2 1)] with t ht hx hh
  rw [exp_neg,one_mul,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [one_mul,show (1:ℝ)/2*o.T t = o.T t/2 by ring] at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh.le (o.npos hx).le]

theorem future_bound {f g : ℝ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l))
    (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (he : ∀ t ≥ s, ∃ b d, HasDerivAt f b t ∧ HasDerivAt g d t ∧ |b| ≤ -d) :
    |f s-l| ≤ g s := by
  apply le_of_tendsto (hf.const_sub (f s)).abs
  filter_upwards [hg,eventually_ge_atTop s] with t ht hst
  exact (variation (f := f) (g := g) hst (fun y hy => he y hy.1)).trans
    (sub_le_self _ ht)

namespace Light
variable (h : Light o C)
include h

theorem pos : 0 < C := zero_lt_one.trans_le h.one

theorem speed : ∀ᶠ t in atTop, o.R t ≤ C*(o.n t*exp (-(o.T t/2))) := by
  filter_upwards [h.rate,eventually_ge_atTop o.a] with t ht hx
  rw [← root_area hx,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

theorem square : ∀ᶠ t in atTop, o.R t ≤ C^2*o.n t^2 := by
  filter_upwards [h.rate,eventually_ge_atTop o.a] with t ht hx
  rw [← root_area hx,← mul_pow]
  exact pow_le_pow_left₀ (exp_pos _).le ht 2

theorem little (K : ℝ) : ∀ᶠ t in atTop, K*o.R t ≤ o.n t := by
  have he := ((vanishes_budget o).const_mul (|K| *C)).eventually_le_const
    (by simp : |K| *C*0 < 2)
  filter_upwards [he,h.speed,eventually_ge_atTop o.a] with t ht hs hx
  unfold budget reach at ht
  linarith only [mul_le_mul_of_nonneg_right ht (o.npos hx).le,
    mul_le_mul_of_nonneg_left hs (abs_nonneg K),
    mul_le_mul_of_nonneg_right (le_abs_self K) (o.rpos hx).le]

theorem bounded {f : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, ∃ v, HasDerivAt f v t ∧ |v| ≤ o.R t) :
    ∃ l, Tendsto f atTop (𝓝 l) ∧ ∀ᶠ t in atTop, |f t-l| ≤ C*budget o t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop o.a).and (hf.and h.speed))
  have he : Tendsto (fun t => C*budget o (max b t)) atTop (𝓝 0) := by
    have ht := (vanishes_budget o).const_mul C
    rw [mul_zero] at ht
    exact ht.congr' ((eventually_ge_atTop b).mono fun t hv => by simp [max_eq_right hv])
  obtain ⟨l,hl,hq⟩ := convergence (f := fun t => f (max b t)) he fun s _ t ht => by
    apply variation (f := f) (g := fun u => C*budget o u) (max_le_max_left _ ht)
    intro u hu
    obtain ⟨hx,⟨v,hv,hy⟩,hs⟩ := hb u ((le_max_left ..).trans hu.1)
    exact ⟨v,_,hv,(dbudget hx).const_mul C,by simpa using hy.trans hs⟩
  refine ⟨l,hl.congr' ((eventually_ge_atTop b).mono fun t hv => by simp [max_eq_right hv]),?_⟩
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (0:ℝ)] with t hv ht
  simpa only [max_eq_right hv] using hq t ht

theorem travel (h0 : o.a = 0) : ∃ l, Tendsto (horizon o) atTop (𝓝 l) := by
  obtain ⟨l,hl,_⟩ := h.bounded (f := horizon o) <|
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht =>
      ⟨_,dhorizon h0 ht,(abs_of_pos (o.rpos (h0.le.trans ht))).le⟩
  exact ⟨l,hl⟩

end Light

end
end Tidal.Uniqueness
