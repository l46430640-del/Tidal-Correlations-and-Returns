import Tidal.Focus.Convergence
import Tidal.FreeFall.Lift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {B : ℝ} {x r w τ : ℝ → ℝ} {v : ℝ → Frame.Vector}

open FreeFall
variable {α : ℝ → ℝ} {u : ℝ → Particle.Velocity}

theorem observer (h : Geodesic s α u) (hA : s.A ≤ A) (B : ℝ) :
    Watch s A B α (elapsed s α u) (fun t => (tangent s α u t).b) (FreeFall.rate s α u) := by
  have ht (t) (hy : t ∈ Icc A B) : s.A ≤ t := hA.trans hy.1
  refine ⟨fun t hy => (h _ (ht t hy)).2.1.continuousAt.continuousWithinAt,
    fun t hy => (h.delapsed (ht t hy)).continuousAt.continuousWithinAt,?_,
    fun t hy => (h _ (ht t hy)).continuous.continuousWithinAt,
    fun t hy => (h _ (hA.trans hy.1.le)).2.1,fun t hy => h.delapsed (hA.trans hy.1.le),?_⟩
  · intro t hy
    have hp := h _ (ht t hy)
    have hb : ContinuousAt (fun t => (u t).b) t := (hp.2.2 Axis.B).continuousAt
    have hg : ContinuousAt (fun t => (u t).G) t := (hp.2.2 Axis.O).continuousAt
    exact (((Quadrature.sm_a s.solution.driven).continuous.continuousAt.comp hp.site).mul
      (hb.div hg hp.1.1.ne')).continuousWithinAt
  intro t hy
  apply projection s _ _ rfl
  unfold FreeFall.tangent FreeFall.rate
  rw [FreeFall.length _ _ (h _ (ht t hy)).1,neg_neg]

/-- Every observer, with arbitrary momentum and on any such vacuum background,
has a finite positive remaining lifetime. The initial strip fixes a single
upper bound strictly below the usual focusing estimate. -/
theorem observers (s : Model) {A : ℝ} (hA : s.A ≤ A) :
    ∃ z ∈ Icc 0 s.P, (∀ y, s.theta (A,z) ≤ s.theta (A,y)) ∧
      ∃ L < 3/s.theta (A,z), ∀ α u, Geodesic s α u →
        Tendsto (elapsed s α u) atTop (𝓝 (limUnder atTop (elapsed s α u))) ∧
        (∀ t ≥ A, 0 < FreeFall.left s α u t) ∧ FreeFall.left s α u A ≤ L := by
  obtain ⟨z,hz,hk,hm⟩ := minimum s A
  obtain ⟨b,c,hc⟩ := collar s A hk
  refine ⟨z,hz,hm,_,div_lt_div_of_pos_right (sub_lt_self _ (gap_pos hc hk)) hk,?_⟩
  intro α u h
  obtain ⟨hl,ht,hb⟩ := Watch.lifetime (h.strict.mono (Ici_subset_Ici.mpr hA))
    (fun B _ => observer h hA B) hc hk hm
  exact ⟨hl,fun t hy => sub_pos.mpr (ht t hy),hb⟩

end
end Tidal.Focus
