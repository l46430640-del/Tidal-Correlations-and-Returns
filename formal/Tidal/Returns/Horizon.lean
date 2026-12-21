import Tidal.Returns.Global
import Tidal.Paths.OneBin
import Tidal.Horizon.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Paths
variable {γ : Route} {R : ℝ → ℝ} {J D : Set ℝ}

theorem Initial.speed (h : Initial s o κ c θ) (p : Point) :
    Paths.speed s p = Reduced.rays s.g p.1 := by
  obtain ⟨_,_,ht,hg⟩ := h.entire p.1
  exact hg.speed_eq ht _

theorem distance (h : Initial s o κ c θ) (hr : Horizon.Remaining R (Reduced.rays s.g))
    (hg : γ.Causal s a b) : |γ.x b-γ.x a| ≤ R (γ.T a)-R (γ.T b) := by
  have hd (t) : HasDerivAt (fun u => -R u) (Reduced.rays s.g t) t := by
    exact (hr.deriv t).neg.congr_deriv (neg_neg _)
  have hc : ContDiff ℝ 1 (fun t => -R t) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt,
      (Reduced.rays_cont s.solution).congr fun t => (hd t).deriv.symm⟩
  rw [← neg_sub_neg (R (γ.T b)) (R (γ.T a))]
  apply Causal.compare hd hc hg.order hg.time hg.position
  filter_upwards [hg.past.directed] with i hi he
  obtain ⟨ht,v,ho,hb,hv⟩ := hi he
  have hw := Paths.causal _ _ hv
  rw [ho,hb,h.speed] at hw
  have hp := hr.positive (γ.T i)
  rw [mul_comm,← div_le_iff₀ hp,← abs_of_pos hp,← abs_div]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht
  rw [sq_abs]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hw

theorem endpoint (h : Initial s o κ c θ) (hr : Horizon.Remaining R (Reduced.rays s.g))
    (hg : γ.Runs s a) :
    ∃ x, Tendsto γ.x atTop (𝓝 x) ∧ ∀ i ≥ a, |γ.x i - x| ≤ R (γ.T i) :=
  Horizon.convergence (hr.limit.comp hg.unbounded)
    fun _ hi _ hj => distance h hr (hg.segment hi hj)

end
end Tidal.Returns
