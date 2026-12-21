import Tidal.Volterra.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [CompleteSpace E] {σ r : ℝ → ℝ} {t : ℝ}
  {x : ℝ → E} {z : E} {Y : Trajectory E}

namespace Clock
variable (h : Clock σ r)
include h

theorem antiderivative (ht : 0 ≤ t) (Y : Trajectory E) :
    HasDerivWithinAt (extend (integral Y) ∘ σ) (r t • extend Y (σ t)) (Ici t) t := by
  apply ((derivative Y (σ t)).scomp t (h.speed t ht)).hasDerivWithinAt.congr_of_mem _
    (self_mem_Ici)
  intro u hu
  exact extend_eq (integral Y) ⟨σ u,Ico_subset_Icc_self (h.range (ht.trans hu))⟩

theorem integrate (hz : x 0 = z) (hc : ContinuousOn x (Ici 0))
    (hd : ∀ s ≥ 0, HasDerivWithinAt x (r s • extend Y (σ s)) (Ici s) s) :
    EqOn x (fun t => z + extend (integral Y) (σ t)) (Ici 0) := by
  intro t ht
  have he : x 0 = z + extend (integral Y) (σ 0) := by
    rw [h.start,show extend (integral Y) 0 = integral Y 0 from extend_eq _ 0,starts,add_zero,hz]
  exact eq_of_has_deriv_right_eq (f' := fun s => r s • extend Y (σ s))
    (fun _ hs => hd _ hs.1) (fun _ hs => (h.antiderivative hs.1 Y).const_add z)
    (hc.mono Icc_subset_Ici_self)
    ((continuousOn_const.add ((continuous_extend _).comp_continuousOn h.regular)).mono
      Icc_subset_Ici_self) he t (right_mem_Icc.mpr ht)

end Clock

end
end Tidal.Volterra
