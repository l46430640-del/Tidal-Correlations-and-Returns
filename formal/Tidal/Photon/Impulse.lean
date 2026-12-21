import Tidal.Photon.Equicontinuity

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {X : Film}

theorem mechanical_continuous (g : FinalGauge o c) : Continuous (mechanical g) := by
  unfold mechanical FinalGauge.first
  fun_prop

theorem massive_drift (h : Travel o l) (g : FinalGauge o c) (z : Space) (ht : 0 ≤ t) :
    |mechanical g (Optical.phase o c z t) - mechanical g (land g z)| ≤
      gain (z.1.1 0) * (o.R t*o.h t) := by
  have hv := (mechanical_continuous g).continuousAt.tendsto.comp (h.tends g z)
  have hu := ((vanishes_R o).mul o.h_zero).const_mul (gain (z.1.1 0))
  rw [mul_zero,mul_zero] at hu
  have hp : Flight o (mark o c (z.1.1 0) (z.1.1 1)) (ray o c z.1) := flies h.zero _ _
  have hb := hu.const_sub (gain (z.1.1 0)*(o.R t*o.h t))
  rw [sub_zero] at hb
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := mechanical g (Optical.phase o c z t))).sub hv).abs
    hb ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  simp only [Function.comp_apply,gauge_value]
  exact g.drift hp ht hs

/-- The endpoint estimate is uniform in transverse momentum and in the
second conserved momentum. It vanishes on axial null orbits. -/
theorem drift (h : Travel o l) (g : FinalGauge o c)
    (hx : (a,X) ∈ tracks o c l) (ht : 0 ≤ t) :
    |mechanical g (atDial o l X t) - mechanical g (X 1)| ≤
      recoil a ((X 0).1.1 0) * (o.R t*o.h t) := by
  have hc : Continuous (fun p : Movie => mechanical g (atDial o l p.2 t)) :=
    (mechanical_continuous g).comp
      (show Continuous (fun p : Movie => p.2 (projIcc _ _ zero_le_one (dial o l t))) by fun_prop)
  refine closure_minimal (s := positive o c l) (t := {p : Movie |
    |mechanical g (atDial o l p.2 t) - mechanical g (p.2 1)| ≤
      recoil p.1 ((p.2 0).1.1 0) * (o.R t*o.h t)}) ?_
    (isClosed_le (hc.sub ((mechanical_continuous g).comp (by fun_prop))).abs
      (by unfold recoil; fun_prop)) hx
  rintro ⟨b,Y⟩ ⟨_,z,he⟩
  change |mechanical g (atDial o l Y t) - mechanical g (Y 1)| ≤ recoil b ((Y 0).1.1 0) * _
  rw [he _ ht,launch h he,landing h g he,momentum_scale,momentum_scale,← mul_sub,abs_mul,abs_abs]
  change _ ≤ recoil b (|b| * z.1.1 0) * _
  rw [← recoil_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (massive_drift h g z ht) (abs_nonneg _)

theorem axial_null (h : Travel o l) (hx : (0,X) ∈ tracks o c l) (hm : (X 0).1.1 = 0)
    (u : unitInterval) : (X u).1.2 1 = (X 1).1.2 1 := by
  obtain ⟨g⟩ := exists_gauge h.zero c
  rcases readings h X u with rfl | ⟨t,ht,_,he⟩
  · rfl
  have hd := drift h g hx ht
  rw [← he] at hd
  simpa [recoil,mechanical,all_momenta h hx u 0,all_momenta h hx 1 0,hm,sub_eq_zero] using hd

theorem invariant (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (u v : unitInterval)
    (hz : X u ∈ alive a) : X v ∈ alive a := by
  by_cases ha : a = 0
  case neg => exact .inl ha
  subst a
  by_cases hm : (X 0).1.1 = 0
  case neg => exact .inr (.inl (by rwa [all_momenta h hx v 0]))
  simp only [alive,mem_ofPred_eq,ne_eq,not_true_eq_false,all_momenta h hx u 0,
    all_momenta h hx v 0,hm,axial_null h hx hm,false_or] at hz ⊢
  exact hz

end
end Tidal.Photon
