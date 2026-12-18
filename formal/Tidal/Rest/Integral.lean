import Tidal.Rest.Kernel

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

variable {k x u : ℝ}

theorem early (h : Range k x) (hu : 0 ≤ u) : 1-exp (-u) ≤ area k x u := by
  have he := decreases (f := fun w => 1-exp (-w)-area k x w) hu (by
    intro w hw
    refine ⟨_,((hasDerivAt_id' w).neg.exp.const_sub 1).sub (darea k x w),?_⟩
    simp only [Pi.neg_apply]
    linarith only [lower h hw.1])
  rw [initial,neg_zero,exp_zero] at he
  linarith only [he]

theorem quadrature (h : Range k x) :
    Tendsto (area k x) atTop (𝓝 (integral k x)) ∧
    1 ≤ integral k x ∧ integral k x ≤ 2 ∧
    ∀ u ≥ 0, |area k x u-integral k x| ≤ 2*exp (-(u/2)) := by
  have hg : Tendsto (fun u : ℝ => 2*exp (-(u/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul 2
  obtain ⟨b,hb,he⟩ := convergence (f := area k x) hg (by
    intro s hs t ht
    apply variation ht
    intro u hu
    refine ⟨_,_,darea k x u,(((hasDerivAt_id' u).div_const 2).neg.exp).const_mul 2,?_⟩
    rw [abs_of_nonneg (show 0 ≤ kernel k x u from sqrt_nonneg _)]
    simp only [Pi.neg_apply]
    linarith only [upper h (hs.trans hu.1)])
  unfold integral
  rw [hb.limUnder_eq]
  refine ⟨hb,?_,?_,he⟩
  · have ht := le_of_tendsto_of_tendsto (tendsto_exp_neg_atTop_nhds_zero.const_sub 1)
      hb ((eventually_ge_atTop 0).mono fun _ hu => early h hu)
    simpa using ht
  have hl := he 0 le_rfl
  simpa [initial] using (neg_le_abs _).trans hl

theorem value {ι : Type} {s : Scale ι} {k x : ι → ℝ}
    (h : ∀ᶠ i in s.u, Range (k i) (x i)) :
    ∃ y > 0, Read s (fun i => integral (k i) (x i)) y ∧
      Read s (fun i => area (k i) (x i) (s.height i/32)) y := by
  obtain ⟨y,hy,hp,_⟩ := (Read.one s).between (Read.two s)
    (h := fun i => integral (k i) (x i))
    (h.mono fun _ hi => (quadrature hi).2.1) (h.mono fun _ hi => (quadrature hi).2.2.1)
  have he : Read s (fun i => exp (-(s.height i/32/2))) 0 :=
    tiny (by norm_num : (0:ℝ)<1/64) (.of_forall fun _ => by linarith)
  have hh := (Read.two s).mul he
  rw [mul_zero] at hh
  refine ⟨y,zero_lt_one.trans_le hp,hy,hy.adjust hh ?_⟩
  filter_upwards [h,s.top.eventually (eventually_gt_atTop 0)] with i hi ht
  exact (quadrature hi).2.2.2 _ (by positivity)

end
end Tidal.Rest
