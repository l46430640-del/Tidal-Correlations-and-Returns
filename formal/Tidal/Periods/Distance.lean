import Tidal.Periods.Chart
import Mathlib.Analysis.Normed.Group.AddCircle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Periods
noncomputable section
open scoped NNReal

open scoped Classical ContDiff ENNReal
variable {E X I : Type} [AddCommGroup E] [TopologicalSpace E]
  [MeasureSpace E]
  [TopologicalSpace X] [MeasureSpace X] [InvolutiveNeg I]
  {π₀ : E → X} {D : Set E} {δ : I → E} {F : E → E}

open Pilot (Plane jump Deck)
open Scattering (Space)
open Transport
variable {P : ℝ} {s : Geometry.Model} {r : Replica.Reference} {T l : ℝ} {μ : Plane}

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

theorem distance (P x y : ℝ) :
    dist (x : AddCircle P) (y : AddCircle P) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem transverse_le (P : ℝ) (x y : Plane) :
    dist (plane P x) (plane P y) ≤ dist x y := by
  rw [plane,plane,Prod.dist_eq]
  exact max_le ((distance _ _ _).trans (dist_le_pi_dist x y 0)) (dist_le_pi_dist x y 1)

theorem orbit_le (x y : Plane) : dist (orbit x) (orbit y) ≤ dist x y := by
  rw [orbit,orbit,Prod.dist_eq]
  exact max_le ((distance _ _ _).trans (dist_le_pi_dist x y 0))
    ((distance _ _ _).trans (dist_le_pi_dist x y 1))

theorem bounds (P : ℝ) (x y : Space) :
    dist (mark P x) (mark P y) ≤ dist x y ∧
    dist (x.1.2 1) (y.1.2 1) ≤ dist (mark P x) (mark P y) := by
  simp only [mark,Prod.dist_eq]
  refine ⟨max_le_max (max_le_max le_rfl (transverse_le ..)) (orbit_le ..),?_⟩
  exact le_max_of_le_left (le_max_of_le_right (le_max_right ..))

theorem compact [Fact (0 < P)] {K : Set (Phase P)} (hk : IsCompact K) :
    ∃ S, IsCompact S ∧ K = mark P '' S := by
  let U := fun d : ℝ => mark P '' ball 0 d
  have hc : K ⊆ ⋃ d, U d := by
    intro y _
    obtain ⟨x,rfl⟩ := (full P).onto y
    exact mem_iUnion.mpr ⟨dist x 0+1,x,mem_ball.mpr (lt_add_one _),rfl⟩
  have hm : Monotone U := fun _ _ h => image_mono (ball_subset_ball h)
  obtain ⟨d,hd⟩ := hk.elim_directed_cover U (fun i => (full P).openMap _ isOpen_ball)
    hc hm.directed_le
  refine ⟨closedBall 0 d ∩ mark P ⁻¹' K,
    (isCompact_closedBall _ _).inter_right (hk.isClosed.preimage (full P).continuous),
    Subset.antisymm ?_ (image_subset_iff.mpr inter_subset_right)⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hd hy
  exact ⟨x,⟨ball_subset_closedBall hx,hy⟩,rfl⟩

end
end Tidal.Periods
