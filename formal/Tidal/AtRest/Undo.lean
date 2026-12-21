import Tidal.AtRest.Parallel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.AtRest
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Transport
open Pilot (Plane)
open FreeFall (track tangentAt)
open scoped Classical
variable {s : Model} {r : Reference} {o : Orbit} {T t x y z : ℝ} {q p : Plane}
variable (h : Radial s r)
include h

theorem pull_add (hT : s.A ≤ T) (x : ℝ) (k : ℤ) :
    pull s r T (x+k • s.P) = pull s r T x+Pilot.jump s.P k := by
  apply Eq.symm
  apply (reverse h hT _ _).mp
  rw [show evolve s 0 T _ = _ from evolve_deck hT 0 (pull s r T x) k,sends h hT]
  ext i
  fin_cases i <;> simp [Still.target]

theorem early (hT : s.A ≤ T) (i : Fin 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U in atTop, ∀ x,
      dist (orbit s 0 (curve s r x) i T) (orbit s 0 (pull s r U x) i T) < ε := by
  have hc := isCompact_Icc (a := 0) (b := s.P) |>.image (embedding h).continuous
  have hu := hc.uniformContinuousAt_of_continuousAt
    (fun q => orbit s 0 q i T) (fun _ _ => (orbit_continuous h hT i).continuousAt)
    (Metric.dist_mem_uniformity he)
  filter_upwards [backward h _ hu,eventually_ge_atTop s.A] with U ht hU x
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico s.period x 0
  rw [zero_add] at hk
  have hh := ht (x-k • s.P) (mem_image_of_mem _ (Ico_subset_Icc_self hk))
  rw [show x = x-k • s.P+k • s.P by abel,period h,pull_add h hU,
    orbit_add,orbit_add]
  exact hh

theorem undo (i : Fin 2) :
    TendstoUniformly (fun T x => orbit s 0 (pull s r T x) i T)
      (fun x => offset s (curve s r x) i) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have ha := div_pos he (by norm_num : (0:ℝ)<3)
  obtain ⟨T,hT,hd⟩ := ((eventually_ge_atTop s.A).and (drift h i ha)).exists
  filter_upwards [early h hT i ha,eventually_ge_atTop T] with U hu hU x
  obtain ⟨hx,hy⟩ := hd x
  apply (dist_triangle _ (orbit s 0 (curve s r x) i T) _).trans_lt
  apply lt_of_le_of_lt (add_le_add le_rfl
    (dist_triangle _ (orbit s 0 (pull s r U x) i T) _))
  linarith only [hx,hu x,hy U hU]

end
end Tidal.AtRest
