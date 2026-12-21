import Tidal.Critical.Limit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Critical
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {V M N : Mat} {t z : ℂ} {s r : ℝ}

structure Ray (M V : Mat) (t : ℂ) : Prop where
  tide : Tide V
  null : invariant V = 0
  slope : ‖t‖ < 1
  starts : M-V = t • Vᴴ
  distance : weight (M-V) = radius M*weight M
  positive : 0 < weight (M-V)
  path : ∀ s ∈ Ioc (0:ℝ) 1, Tide (along V t s) ∧
    weight (M-along V t s) = (1-s)*(radius M*weight M) ∧ invariant (along V t s) ≠ 0
  coeff : coefficient M V t ≠ 0
  limit : Tendsto (fun s : ℝ => (s:ℂ)^order V * special (along V t s))
    (𝓝[>] 0) (𝓝 (coefficient M V t))
  peak : Tendsto (fun s => ‖special (along V t s)‖) (𝓝[>] 0) atTop

theorem ray_of (p : Tide M) (hs : ‖invariant M‖ < power M) (he : special M ≠ 0) :
    ∃ V t, Ray M V t := by
  obtain ⟨V,t,hv,h,ht,hu,hd⟩ := projection p hs
  have hn : invariant M ≠ 0 := fun hz => he (by simp [special,show Matrix.trace (M^2) = 0 from hz])
  have hx := Precision.size ((norm_nonneg _).trans_lt hs) (distance h ht hd)
  have hc : third M ≠ 0 := fun hz => he (by simp [special,show Matrix.trace (M^3) = 0 from hz])
  refine ⟨V,t,hv,h,hu,ht,hx,?_,?_,nonzero ht hn hc,asymptotic h ht hn,diverges h ht hn hc⟩
  · rw [Precision.frobenius,norm_pos_iff,sub_ne_zero]
    exact fun he' => hn (he'.symm ▸ h)
  intro s hs
  exact ⟨valid hv _,by rw [position ht hs.2,hx],clear h ht hn hs.1⟩

theorem ray (p : Tide M) (he : Outside (special M)) : ∃ V t, Ray M V t :=
  ray_of p (p.strict he) he.ne

theorem excursions (p : Tide M) (he : Outside (special M)) (B : ℝ) :
    ∃ N, Tide N ∧ weight (M-N) < radius M*weight M ∧ invariant N ≠ 0 ∧ B < ‖special N‖ := by
  obtain ⟨V,t,h⟩ := ray p he
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hv : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,ht,hx⟩ := (hu.and (hv.and (h.peak.eventually (eventually_gt_atTop B)))).exists
  obtain ⟨hn,hl,hq⟩ := h.path s ⟨hs,(show s < 1 from ht).le⟩
  have hp := h.positive.trans_eq h.distance
  exact ⟨_,hn,hl.trans_lt (mul_lt_of_lt_one_left hp (sub_lt_self _ hs)),hq,hx⟩

theorem threshold (p : Tide M) (he : Outside (special M)) (hr : 0 ≤ r) :
    (∀ B : ℝ, ∃ N : Mat, Tide N ∧ weight (M-N) < r*weight M ∧
      invariant N ≠ 0 ∧ B < ‖special N‖) ↔ radius M ≤ r := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨_,_,hd,_,hp⟩ := h (6*(1+r)^6/(radius M^2-r^2)^3)
    exact hp.not_ge (p.bounded he hr hh hd.le).2
  intro h B
  obtain ⟨N,hN,hx,hy⟩ := excursions p he B
  exact ⟨N,hN,hx.trans_le (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)),hy⟩

end
end Tidal.Critical
