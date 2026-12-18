import Tidal.Liouville.Area

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

/-! A direct global inverse argument on a fixed momentum plane.
At the closest point of the image to a proposed target the inverse
linearization gives a descent direction unless the point is the
target. No global negative-time hypothesis on the metric is needed. -/

variable {f : Plane → Plane} {t : ℝ}

def BoundedDrift (f : Plane → Plane) := ∃ B, ∀ p, ‖f p-p‖ ≤ B

theorem BoundedDrift.proper (h : BoundedDrift f) (hf : Continuous f) : IsProperMap f := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hf,?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := Plane),← tendsto_norm_atTop_iff_cobounded]
  obtain ⟨B,hB⟩ := h
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right _ (-B) tendsto_norm_cobounded_atTop)
  intro p
  have hp := norm_sub_norm_le p (f p)
  rw [norm_sub_rev] at hp
  linarith only [hp,hB p]

theorem onto (hf : IsProperMap f) (hd : ∀ p, ∃ D : Vertical, HasFDerivAt f D p ∧ D.det = 1) :
    Function.Surjective f := by
  intro y
  obtain ⟨hc,ht⟩ := isProperMap_iff_tendsto_cocompact.mp hf
  obtain ⟨p,hp⟩ := (hc.sub (continuous_const (y := y))).norm.exists_forall_le
    (tendsto_atTop_mono (fun p => by
      simpa [sub_eq_add_neg] using norm_sub_norm_le (f p) y)
      (tendsto_atTop_add_const_right _ (-‖y‖) (tendsto_norm_cocompact_atTop.comp ht)))
  refine ⟨p,?_⟩
  by_contra hn
  have hb := norm_sub_pos_iff.mpr hn
  obtain ⟨D,hD,hdet⟩ := hd p
  obtain ⟨v,hv⟩ : ∃ v, D v = y-f p :=
    (D.toLinearMap.equivOfDetNeZero (by rw [show D.toLinearMap.det = 1 from hdet]; exact one_ne_zero)).surjective _
  have ha : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have he := hD.comp_hasDerivAt_of_eq (0:ℝ) ha (by simp)
  have hu := he.isLittleO.bound (half_pos hb)
  obtain ⟨s,hs,h₁,h₂⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s := Ioi _))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT one_pos))).exists
  simp only [Function.comp_apply,zero_smul,add_zero,sub_zero,hv,Real.norm_of_nonneg h₁.le] at hs
  rw [show f (p+s • v)-f p-s • (y-f p) =
      f (p+s • v)-y-(1-s) • (f p-y) by module] at hs
  have hm := (norm_sub_norm_le _ _).trans hs
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h₂.le)] at hm
  change ∀ q, ‖f p-y‖ ≤ ‖f q-y‖ at hp
  linarith only [hm,hp (p+s • v),mul_pos h₁ hb]

theorem finite_drift (a : Mark) (x : State) (ht : 0 ≤ t) : BoundedDrift (sheet a x t) := by
  have hC := isCompact_Icc.image_of_continuousOn (Flux.arc x t).cont
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn (continuous_cost a).continuousOn
  refine ⟨M*t,fun p => ?_⟩
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun s => sheet a x s p) (move a (flow a u (x,p))) u :=
    (ContinuousLinearMap.snd ℝ State Plane).hasFDerivAt.comp_hasDerivAt u (dflow _ _ hu.1)
  have hs (u : ℝ) (hu : u ∈ Icc 0 t) : ‖deriv (fun s => sheet a x s p) u‖ ≤ M := by
    rw [(hd u hu).deriv,move,projection a _ hu.1]
    exact (speed_bound (sky_good _) _ _).trans
      ((le_abs_self _).trans (hM _ (mem_image_of_mem _ hu)))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hu => (hd s hu).differentiableAt) hs (convex_Icc ..)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rwa [sheet_zero,sub_zero,Real.norm_of_nonneg ht] at h

theorem bijective (a : Mark) (x : State) (ht : 0 ≤ t) : Function.Bijective (sheet a x t) :=
  ⟨sheet_inj a x ht,onto ((finite_drift a x ht).proper (continuous a x ht)) (jacobian a x ht)⟩

end
end Tidal.Liouville
