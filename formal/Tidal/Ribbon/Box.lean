import Tidal.Ribbon.Power

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}

def misses (K : Set Datum) (δ T : ℝ) := {D ∈ K | ¬Balanced δ (launch T D)}

theorem closed_balanced (δ : ℝ) : IsClosed {x | Balanced δ x} := by
  simp only [LongWave.Balanced,Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun ht => ?_
  have h := (Flux.differentiable ht).continuous
  exact isClosed_le (Real.continuous_exp.comp ((continuous_const (y := -δ)).mul ((continuous_apply 0).comp h)))
    (Selection.cont_n.comp h)

theorem launch_measurable : Measurable (Function.uncurry launch) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry,launch] <;> fun_prop

theorem misses_measurable (h : MeasurableSet K) (δ T : ℝ) : MeasurableSet (misses K δ T) :=
  h.inter ((launch_measurable.comp (measurable_const.prodMk measurable_id))
    (closed_balanced δ).isOpen_compl.measurableSet)

theorem choose (hK : IsCompact K) (hp : ∀ D ∈ K, 0 < D 0 ∧ 0 < D 1) :
    ∃ a b C, Bounds a b C ∧ ∀ D ∈ K, Fits a C D := by
  rcases K.eq_empty_or_nonempty with rfl|hk
  · exact ⟨1,1/16,1,by constructor <;> norm_num,by simp⟩
  obtain ⟨D,hD,hd⟩ := hK.exists_isMinOn hk (continuous_apply 0).continuousOn
  have h₀ := (hp D hD).1
  have hc : ContinuousOn (launch 0) K := by
    apply continuousOn_pi.mpr
    intro i
    have h₁ : ContinuousOn (fun x : Datum => log (x 1)) K :=
      (continuous_apply 1).continuousOn.log (fun x hx => (hp x hx).2.ne')
    fin_cases i <;> simp [launch] <;> fun_prop
  obtain ⟨E,_,he⟩ := hK.exists_isMaxOn hk (Selection.cont_h.comp_continuousOn hc)
  let a := D 0/2
  let C := max 1 (State.h (launch 0 E))
  have ha : 0 < a := half_pos h₀
  have h₁ : 1 ≤ C := le_max_left ..
  have h₂ := one_pos.trans_le h₁
  let b := min 1 (a^2/(16*C))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a,b,C,⟨h₁,ha,hb,min_le_left .., (le_div_iff₀' (by positivity)).mp
    (min_le_right ..)⟩,fun F hF => ⟨?_,(hp F hF).2,(he hF).trans (le_max_right ..)⟩⟩
  rw [show 2*a = D 0 by unfold a; ring]
  exact hd hF

end
end Tidal.Ribbon
