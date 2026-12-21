import Tidal.Paths.Fixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

structure Timelike (γ : Route) (s : Model) (a : ℝ) : Prop extends γ.Runs s a where
  strict : ∀ t ≥ a, s.metric (γ.point t) (γ.vector t) (γ.vector t) < 0

theorem Timelike.clock (h : Timelike γ s a) : StrictMonoOn (γ.length s a) (Ici a) := by
  intro i hi j _ hij
  rw [← h.toRuns.add hi hij.le]
  apply lt_add_of_pos_right
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (h.toRuns.segment hi hij.le).integrable
    (fun t ht => sqrt_pos.mpr (neg_pos.mpr (h.strict t (le_trans hi ht.1.le)))) hij

theorem lift_smooth (hf : Continuous f) (x : ℝ) : ContDiff ℝ 1 (lift x f).y := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (lift_motion hf _ t).differentiableAt,
    hf.congr fun t => (lift_motion hf x t).deriv.symm⟩

def passenger (s : Model) (x : ℝ) (g : ℝ → ℝ) := lift x (turn s x g)

theorem tangent (s : Model) (x : ℝ) (hg : Continuous g) (hp : 0 < g t) (hl : g t ≤ 1) :
    let γ := passenger s x g
    s.metric (γ.point t) (γ.vector t) (γ.vector t) = -(s.N (t,x)*g t)^2 := by
  dsimp only [passenger]
  rw [lift_vector (turn_cont s x hg)]
  exact metric _ _ hp.le hl

theorem rides (s : Model) (x : ℝ) (hg : Continuous g)
    (hh : ∀ t ≥ a, 0 < g t ∧ g t ≤ 1) :
    Timelike (passenger s x g) s a ∧
    ∀ t ≥ a, (passenger s x g).rate s t = s.N (t,x)*g t := by
  let γ := passenger s x g
  have he (t) (ht : a ≤ t) : s.metric (γ.point t) (γ.vector t) (γ.vector t) < 0 := by
    rw [show s.metric (γ.point t) _ _ = _ from tangent s x hg (hh t ht).1 (hh t ht).2]
    exact neg_neg_of_pos (sq_pos_of_pos (mul_pos (s.Npos _) (hh t ht).1))
  refine ⟨⟨⟨tendsto_id,?_⟩,he⟩,?_⟩
  · intro b hb
    exact ⟨hb,contDiff_id.contDiffOn.absolutelyContinuousOnInterval,
      contDiffOn_const.absolutelyContinuousOnInterval,
      (lift_smooth (turn_cont s x hg) x).contDiffOn.absolutelyContinuousOnInterval,
      contDiffOn_const.absolutelyContinuousOnInterval,
      .of_forall fun t ht => ⟨by change 0 ≤ deriv id t; simp,(he t ht.1).le⟩⟩
  intro t ht
  rw [Route.rate,tangent s x hg (hh t ht).1 (hh t ht).2,neg_neg,
    sqrt_sq (mul_pos (s.Npos _) (hh t ht).1).le]

end
end Tidal.Paths
