import Tidal.Kinetic.Chain
import Tidal.Kinetic.Orientation
import Tidal.Kinetic.Support

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

theorem Critical.active (h : Critical q) (ht : o.a ≤ t) (hs : o.s t ≠ 0)
    (hx : -q < cosine o t) :
    ∃ d, HasDerivAt (virial q o) d t ∧ d ≤ o.n t*(o.p t^2-q^2*o.e t) := by
  let σ := side o t
  have hd := o.flow _ ht
  have hv := speed_pos ht
  have hσ : σ^2 = 1 := sign_sq ..
  have hh : σ*o.s t*(σ*(-o.R t^2*sinh (o.s t)*cosh (o.s t))) ≤
      (σ*o.p t)^2-speed o t^2 := by
    rw [show ∀ a b : ℝ, σ*a*(σ*b) = a*b from fun a b => by
      linear_combination a*b*hσ, mul_pow σ,hσ,square ht,Orbit.e,Orbit.j,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (Orbit.radial_force (o.s t)).1 (sq_nonneg (o.R t))]
  have he : 0 < σ*o.s t := (sign_abs o t).symm ▸ abs_pos.mpr hs
  have hz : -2*o.n t*o.j t^2/(2*√(o.e t)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [mul_nonneg hd.lapse.le (sq_nonneg (o.j t))]) (by positivity)
  obtain ⟨d,hg,hr⟩ := chain_bound (V := speed o) h hd.hn (by linarith [hd.twist])
    hd.lapse (hd.hs.const_mul σ) he (hd.hp.const_mul σ) hh ((o.de ht).sqrt (positive ht).ne')
    hz hv hx (below ht hs)
  rw [mul_pow,hσ,one_mul,square ht] at hr
  refine ⟨d,hg.congr_of_eventuallyEq ?_,hr⟩
  filter_upwards [near ht hs] with u hu
  rw [virial,cosine,← sign_abs,hu]

theorem Critical.supports (h : Critical q) (ht : o.a ≤ t) :
    ∃ (G : ℝ → ℝ) (d : ℝ), G t = virial q o t ∧ (∀ u ≥ o.a, G u ≤ virial q o u) ∧
      HasDerivAt G d t ∧ d ≤ o.n t*(o.p t^2-q^2*o.e t) := by
  have hz : virial q o t = 0 → q^2*o.e t ≤ o.p t^2 →
      ∃ (G : ℝ → ℝ) (d : ℝ), G t = virial q o t ∧ (∀ u ≥ o.a, G u ≤ virial q o u) ∧
        HasDerivAt G d t ∧ d ≤ o.n t*(o.p t^2-q^2*o.e t) :=
    fun he hp => ⟨fun _ => 0,0,he.symm,fun _ hu => h.nonneg hu,hasDerivAt_const t 0,
      mul_nonneg (o.npos ht).le (sub_nonneg.mpr hp)⟩
  by_cases hs : o.s t = 0
  · refine hz (by simp [virial,hs]) ?_
    rw [show o.e t = o.p t^2 by simp [Orbit.e,Orbit.j,hs]]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [h.gap])
  rcases le_or_gt (cosine o t) (-q) with hx|hx
  · refine hz (by rw [virial,h.off hx,mul_zero]) ?_
    rw [← cosine_sq ht]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.pos]) (positive ht).le
  obtain ⟨d,hg,hd⟩ := h.active ht hs hx
  exact ⟨_,d,rfl,fun _ _ => le_rfl,hg,hd⟩

theorem Critical.change (h : Critical q) (ht : o.a ≤ t) (hu : t ≤ u)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc t u, ∃ z, HasDerivAt f z x ∧
      o.n x*(o.p x^2-q^2*o.e x) ≤ z) : virial q o u-virial q o t ≤ f u-f t := by
  have hc : ContinuousOn f (Icc t u) := by
    intro x hx
    obtain ⟨z,hz,_⟩ := hf x hx
    exact hz.continuousAt.continuousWithinAt
  have hv : ContinuousOn (virial q o) (Icc t u) :=
    fun _ hx => (h.continuous (ht.trans hx.1)).continuousWithinAt
  suffices (virial q o-f) u ≤ (virial q o-f) t by
    simp only [Pi.sub_apply] at this
    linarith
  apply support hu (hv.sub hc)
  intro x hx
  obtain ⟨z,hz,hy⟩ := hf x hx
  obtain ⟨G,d,he,hg,hd,hb⟩ := h.supports (ht.trans hx.1)
  exact ⟨G-f,d-z,congrArg (· - f x) he,fun _ hw => sub_le_sub (hg _ (ht.trans hw.1)) le_rfl,
    hd.sub hz,sub_nonpos.mpr (hb.trans hy)⟩

def excess (o : Orbit) (c t u : ℝ) :=
  (1-c)*o.R t^2*o.amp u+c*o.e u

theorem gain_deriv (ht : o.a ≤ u) (c t : ℝ) :
    HasDerivAt (excess o c t)
      (2*o.n u*((1-c)*o.R t^2*(o.p u^2/o.R u^2)-c*o.j u^2)) u := by
  apply (((o.damp ht).const_mul ((1-c)*o.R t^2)).add ((o.de ht).const_mul c)).congr_deriv
  ring

theorem Critical.excess (h : Critical q) (ht : o.a ≤ t) (hu : t ≤ u) :
    virial q o u-virial q o t ≤
      Kinetic.excess o (q^2) t u/2-Kinetic.excess o (q^2) t t/2 := by
  apply h.change ht hu
  intro x hx
  have ha := ht.trans hx.1
  have hr := o.rpos ha
  have hn := o.npos ha
  refine ⟨_,(gain_deriv ha (q^2) t).div_const 2,?_⟩
  have hd : o.p x^2 ≤ o.R t^2*(o.p x^2/o.R x^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (o.R t^2)]
    gcongr
    exact o.R_le ht hx.1
  unfold Orbit.e
  linarith only [mul_le_mul_of_nonneg_left hd
    (mul_nonneg hn.le (show 0 ≤ 1-q^2 by linarith [h.gap]))]

theorem Critical.growth (h : Critical q) (ht : o.a ≤ t) (hz : o.s t = 0) (hu : t ≤ u) :
    o.amp t ≤ (1-q^2+q^2*(o.R u/o.R t)^2)*o.amp u := by
  have hh := h.excess ht hu
  rw [show virial q o t = 0 by simp [virial,hz],sub_zero] at hh
  have he := (h.nonneg (ht.trans hu)).trans hh
  have hr := o.rpos ht
  have hr' := o.rpos (ht.trans hu)
  unfold Kinetic.excess at he
  rw [show o.e t = o.R t^2*o.amp t by rw [Orbit.amp,mul_div_cancel₀ _ (by positivity)],
      show o.e u = o.R u^2*o.amp u by rw [Orbit.amp,mul_div_cancel₀ _ (by positivity)]] at he
  field_simp
  linarith only [he]

end
end Tidal.Kinetic
