import Tidal.Transport.Axial
import Tidal.Focus.Convergence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l t : ℝ} {μ q : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

open FreeFall (track tangentAt)
open Turn Uniqueness Optical

/-- Boundedness of one lifted trajectory of nonzero final momentum
already forces finite optical length. -/
theorem distance_of_bounded (h : Radial s r) (hr : residual s μ q ≠ 0)
    {b : ℝ} (hb : ∀ᶠ t in atTop, |r.line (track s μ q) t| ≤ b) :
    ∃ l, Travel r.o l := by
  let v := residual s μ q/|residual s μ q|
  have hv : |v| = 1 := by unfold v; rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hr)]
  have ht := (((h.axial hr).axis.comp r.late).const_mul v)
  have hu : v*(residual s μ q/|residual s μ q|) = 1 := by
    change v*v = 1
    rw [← sq,← sq_abs,hv,one_pow]
  rw [hu] at ht
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    (hb.and (ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))))
  have hd (t : ℝ) (hs : t ∈ Ici A) := dhorizon h.zero (hA t hs).1
  have hm : StrictMonoOn (horizon r.o) (Ici A) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have hs := interior_subset ht
    rw [(hd t hs).deriv]
    exact r.o.rpos (h.zero.le.trans (hA t hs).1)
  have hz (t : ℝ) (hs : A ≤ t) : |v*r.line (track s μ q) t| ≤ b := by
    rw [abs_mul,hv,one_mul]; exact (hA t hs).2.1
  refine ⟨_,h.zero,(Focus.clock_limit hm (b := 4*b) ?_).1⟩
  intro B hB
  have hi := deriv_compare (f := fun u => horizon r.o u/2)
    (g := fun u => v*r.line (track s μ q) u) hB.le fun u h' => by
      obtain ⟨hs,_,hy⟩ := hA u h'.1
      refine ⟨_,_,(hd u h'.1).div_const 2,((h.geodesic μ q).angle u hs).const_mul v,?_⟩
      rw [mul_left_comm]
      exact (mul_one_div ..).symm.le.trans (mul_le_mul_of_nonneg_left hy.le
        (r.o.rpos (h.zero.le.trans hs)).le)
  linarith only [hi,(abs_le.mp (hz A le_rfl)).1,(abs_le.mp (hz B hB.le)).2]

end
end Tidal.Periods
