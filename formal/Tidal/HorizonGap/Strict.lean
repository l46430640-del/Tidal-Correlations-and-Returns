import Tidal.HorizonGap.Twin
import Tidal.Stability.Touch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

theorem lift_off {f : ℝ → ℝ} (ha : f A = 0) (hc : ContinuousOn f (Ici A))
    (h : ∀ t > A, f t ≤ 0 → ∃ v > (0 : ℝ), HasDerivAt f v t) (ht : A < t) : 0 < f t := by
  by_contra! hh
  have hn : ∃ s ∈ Ioc A t, IsMinOn f (Icc A t) s := by
    obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le)
      (hc.mono Icc_subset_Ici_self)
    rcases hs.1.eq_or_lt with heq|hl
    · subst s
      exact ⟨t,⟨ht,le_rfl⟩,fun _ hu => hh.trans (ha.symm.le.trans (he hu))⟩
    exact ⟨s,⟨hl,hs.2⟩,he⟩
  obtain ⟨s,hs,hm⟩ := hn
  obtain ⟨v,hv,hd⟩ := h s hs.1 ((hm (right_mem_Icc.mpr ht.le)).trans hh)
  apply hv.not_ge
  apply Stability.left (hasDerivAt_const s (f s)) hd rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.1)] with u hu h₁
  exact hm (show u ∈ Icc A t from ⟨(mem_Ioi.mp h₁).le,(mem_Iio.mp hu).le.trans hs.2⟩)

theorem base_speed (g : World) (t : ℝ) : rays g t = exp (-t)/density g t := (g.light _).symm

namespace Twin
variable (h : Twin o κ P g)
include h

theorem pos (ht : o.a < t) : 0 < error o κ g t := by
  refine lift_off h.zero (fun s hs => (h.d_error hs).continuousAt.continuousWithinAt)
    (fun s hs hn => ⟨_,?_,h.d_error hs.le⟩) ht
  have ha : 0 < o.e o.a := o.active
  have hx : 0 < vertical o κ g s := positive ..
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
    (div_pos (mul_pos (exp_pos _) (strict_defect hs)) two_pos))

theorem ordered (ht : o.a < t) : o.n t < vertical o κ g t :=
  sub_pos.mp (pos_of_mul_pos_right (h.pos ht) (exp_pos _).le)

theorem ge (ht : o.a ≤ t) : o.n t ≤ vertical o κ g t := by
  rcases ht.eq_or_lt with rfl|ht
  · exact h.same.ge
  exact (h.ordered ht).le

theorem faster (hw : Radial o κ c θ L G) (ht : clock o κ o.a < t) :
    rays g t < rays G t := by
  obtain ⟨s,hs,rfl⟩ := time_after le_rfl ht.le
  have hu := hs.lt_of_ne (fun he => ht.ne (congrArg (clock o κ) he))
  rw [base_speed,rays,hw.light hs]
  exact div_lt_div_of_pos_left (exp_pos _) (o.npos hs) (h.ordered hu)

/-- Wherever the radial horizon is finite it strictly exceeds the vertical
one, even at the matching slice. No smallness or genericity is needed. -/
theorem longer (hw : Radial o κ c θ L G) (hr : Remaining R (rays G))
    (hv : Remaining V (rays g)) (ht : clock o κ o.a ≤ t) : V t < R t := by
  have he : StrictAntiOn (fun u => R u-V u) (Ici (clock o κ o.a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun u _ => ((hr.deriv u).sub (hv.deriv u)).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro u hu
    change deriv (R - V) u < 0
    rw [((hr.deriv u).sub (hv.deriv u)).deriv]
    exact sub_neg.mpr (neg_lt_neg (h.faster hw hu))
  have h₀ : t < t+1 := by linarith
  have hh := le_of_tendsto (hr.limit.sub hv.limit)
    ((eventually_ge_atTop (t+1)).mono fun u hu =>
      he.antitoneOn (mem_Ici.mpr (ht.trans h₀.le)) (mem_Ici.mpr ((ht.trans h₀.le).trans hu)) hu)
  linarith only [hh,he (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans h₀.le)) h₀]

end Twin

end
end Tidal.HorizonGap
