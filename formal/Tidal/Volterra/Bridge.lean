import Tidal.Volterra.Integrate
import Tidal.Volterra.Run

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}


variable {z : E} {a : ℝ → P} {x y : ℝ → E} {r σ : ℝ → ℝ} {t : ℝ}

variable [CompleteSpace E] {b : E}

theorem Runs.finish (j : Runs a r U f z x) (h : Clock σ r)
    (hf : ContinuousOn f U) (hp : EqOn (extend p ∘ σ) a (Ici 0))
    (hb : Tendsto x atTop (𝓝 b)) (hu : (p 1,b) ∈ U) :
    ∃ X, Solves p U f z X ∧ X 1 = b ∧ EqOn (extend X ∘ σ) x (Ici 0) := by
  obtain ⟨X,he,hX⟩ := h.compactify j.continuous hb
  have hs : Safe p U X := by
    intro u
    change (p u,X u) ∈ U
    rcases u.2.2.eq_or_lt with hv|hv
    · rwa [show u = 1 from Subtype.ext hv,he]
    obtain ⟨ht,hσ⟩ := h.right (show (u:ℝ) ∈ Ico (0:ℝ) 1 from ⟨u.2.1,hv⟩)
    have hh := j.inside _ ht
    rw [← hp ht,Function.comp_apply,← hX _ ht,hσ,extend_eq,extend_eq] at hh
    exact hh
  refine ⟨X,⟨hs,?_⟩,he,fun t ht => hX t ht⟩
  have hd (t) (ht : 0 ≤ t) : HasDerivWithinAt x
      (r t • extend (transform p f X) (σ t)) (Ici t) t := by
    have ha : extend p (σ t) = a t := hp ht
    have hh : extend (transform p f X) (σ t) = f (extend p (σ t),extend X (σ t)) :=
      transform_apply hf hs (projIcc _ _ zero_le_one _)
    rw [hh,ha,hX t ht]
    exact j.rate t ht
  apply h.dense
  intro t ht
  change extend X (σ t) - extend (integral _) (σ t) = z
  rw [hX t ht,h.integrate j.start j.continuous hd ht,add_sub_cancel_right]

theorem Solves.run (s : Solves p U f z X) (h : Clock σ r)
    (hf : ContinuousOn f U) (hp : EqOn (extend p ∘ σ) a (Ici 0)) :
    Runs a r U f z (extend X ∘ σ) := by
  refine ⟨?_,(continuous_extend X).comp_continuousOn h.regular,?_,?_⟩
  · rw [Function.comp_apply,h.start,show extend X 0 = X 0 from extend_eq _ 0,s.start]
  · intro t ht
    rw [← hp ht]
    exact s.1 (projIcc _ _ zero_le_one _)
  intro t ht
  have hh : extend (transform p f X) (σ t) = f (extend p (σ t),extend X (σ t)) :=
    transform_apply hf s.1 (projIcc _ _ zero_le_one _)
  have hd := (h.antiderivative ht (transform p f X)).const_add z
  rw [hh,show extend p (σ t) = a t from hp ht] at hd
  apply hd.congr_of_mem _ (self_mem_Ici)
  intro u _
  exact congrArg (fun y : Trajectory E => extend y (σ u)) s.formula

end
end Tidal.Volterra
