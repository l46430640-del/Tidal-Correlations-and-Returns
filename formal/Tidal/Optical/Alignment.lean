import Tidal.Optical.Beam

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Optical
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra
open scoped Classical ContDiff

variable {o : Orbit} {t c m k : ℝ} {p : ℝ → Plane}

variable {a : Mark} {r x ρ : ℝ}

/-- Rate of approach to the limiting null direction. The remaining
orbit velocity and the longitudinal deficit use different scales. -/
structure Alignment (o : Orbit) (a : Mark) (r : ℝ) (u : ℝ → Velocity) : Prop where
  axis : Tendsto (fun t => (u t).b/(u t).G) atTop (𝓝 (r/|r|))
  speed : Tendsto (fun t => (1/(u t).G)/√(o.φ t)) atTop (𝓝 0)
  first : Tendsto (fun t => (u t).x/(u t).G/√(o.φ t)) atTop (𝓝 0)
  second : Tendsto (fun t => (u t).y/(u t).G/√(o.φ t)) atTop (𝓝 (mismatch a/|r|))
  gap : Tendsto (fun t => (1-|(u t).b/(u t).G|)/o.φ t) atTop
    (𝓝 (mismatch a^2 / (2*r^2)))

theorem alignment (o : Orbit) (a : Mark) (hr : Tendsto (fun t => p t 1) atTop (𝓝 r))
    (hne : r ≠ 0) : Alignment o a r (velocity o a p) := by
  have hw := energy_limit o a hr
  have hn := abs_ne_zero.mpr hne
  have hv := eventually_ge_atTop o.a
  have he := height_zero o p
  have hb : Tendsto (fun t => o.R t*root (o.s t) (p t 0)) atTop (𝓝 0) := by
    have hg := ((vanishes_R o).mul he).sqrt
    rw [zero_mul,sqrt_zero] at hg
    apply hg.congr'
    filter_upwards [hv] with t ht
    change √(o.R t*(o.R t*cone (o.s t) (p t 0))) = _
    rw [← mul_assoc,← sq,sqrt_mul (sq_nonneg _),sqrt_sq (o.rpos ht).le]
    rfl
  refine ⟨(hr.div hw hn).congr' (hv.mono fun _ ht => angular_eq ht _ _ _),?_,?_,?_,?_⟩
  · have hx := hb.div hw hn
    rw [zero_div] at hx
    exact hx.congr' (hv.mono fun _ ht => (scaled ht a _ _).2.2.symm)
  · have hx := (he.const_mul a.m).div hw hn
    rw [mul_zero,zero_div] at hx
    exact hx.congr' (hv.mono fun _ ht => (scaled ht a _ _).1.symm)
  · exact ((offset_limit o a p).div hw hn).congr'
      (hv.mono fun _ ht => (scaled ht a _ _).2.1.symm)
  have hd := hw.mul (hw.add hr.abs)
  rw [← two_mul,mul_left_comm,← sq,sq_abs] at hd
  exact ((mass_coefficient o a p).div hd (by positivity)).congr'
    (hv.mono fun _ ht => (deficit ht a p).symm)

theorem Alignment.fast {u : ℝ → Velocity} (h : Alignment o a r u)
    (hpos : ∀ t ≥ o.a, 0 < (u t).G) (hne : r ≠ 0) : Fast u := by
  have hp := (limits o).2.2.2.sqrt
  rw [sqrt_zero] at hp
  have hh {f : ℝ → ℝ} {x : ℝ} (hf : Tendsto (fun t => f t / √(o.φ t)) atTop (𝓝 x)) :
      Tendsto f atTop (𝓝 0) := by
    have hi := hf.mul hp
    rw [mul_zero] at hi
    exact hi.congr' ((eventually_ge_atTop o.a).mono fun t ht =>
      div_mul_cancel₀ _ (sqrt_pos.mpr (o.φpos ht)).ne')
  refine ⟨?_,hh h.first,hh h.second,?_⟩
  · have hd := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hh h.speed,(eventually_ge_atTop o.a).mono fun t ht =>
        show 0 < 1/(u t).G from one_div_pos.mpr (hpos t ht)⟩)
    simpa [Function.comp_def] using hd
  have hn := h.axis
  rcases hne.lt_or_gt with hl|hl
  · right
    rwa [abs_of_neg hl,div_neg,div_self hne] at hn
  left
  rwa [abs_of_pos hl,div_self hne] at hn

end
end Tidal.Optical
