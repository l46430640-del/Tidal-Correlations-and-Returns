import Tidal.Kinetic.Estimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

/-! The energy average is taken in area time, dT = n dλ. -/

def density (o : Orbit) (c t : ℝ) := o.n t*(o.p t^2-c*o.e t)

def work (o : Orbit) (c t u : ℝ) := ∫ r in t..u, density o c r

theorem primitive (ht : o.a ≤ t) (c : ℝ) :
    ∃ F : ℝ → ℝ, F t = 0 ∧ ∀ u ≥ t, HasDerivAt F (density o c u) u ∧
      F u = work o c t u := by
  let g := fun u => density o c (max t u)
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hm := ht.trans (le_max_left t u)
    have hd := o.flow _ hm
    have hf : ContinuousAt (density o c) (max t u) :=
      hd.hn.continuousAt.mul ((hd.hp.continuousAt.pow 2).sub
        (continuousAt_const.mul (o.de hm).continuousAt))
    exact hf.comp (continuousAt_const.max (continuousAt_id' u))
  refine ⟨fun v => ∫ r in t..v, g r,intervalIntegral.integral_same,fun u hu => ?_⟩
  constructor
  · have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t u)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
    exact hd.congr_deriv (by rw [show g u = density o c (max t u) from rfl,max_eq_right hu])
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hu] at hy
    exact congrArg (density o c) (max_eq_right hy.1)

theorem Critical.integral (h : Critical q) (ht : o.a ≤ t) (hu : t ≤ u) :
    virial q o u-virial q o t ≤ work o (q^2) t u := by
  obtain ⟨F,hF,hd⟩ := primitive ht (q^2)
  have hi := h.change (f := F) ht hu (fun _ hx => ⟨_,(hd _ hx.1).1,le_rfl⟩)
  rwa [(hd _ hu).2,hF,sub_zero] at hi

theorem Critical.share (h : Critical q) (ht : o.a ≤ t) (hz : o.s t = 0) (hu : t ≤ u) :
    0 ≤ work o (q^2) t u := by
  have hi := h.integral ht hu
  rw [show virial q o t = 0 by simp [virial,hz],sub_zero] at hi
  exact (h.nonneg (ht.trans hu)).trans hi

end
end Tidal.Kinetic
