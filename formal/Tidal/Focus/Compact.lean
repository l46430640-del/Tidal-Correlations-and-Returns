import Tidal.Focus.Curve

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

/-- Compact families of controls. The prescribed continuous trajectory
need not itself be Lipschitz. -/
def Mod (r : V) (k : ℝ) (x : I → ℝ) :=
  ∀ s t, |x s-x t| ≤ |r s-r t| + k*|(s:ℝ)-t|

def Run (r : V) (k b : ℝ) := {x : V | (∀ t, |x t| ≤ b) ∧ Mod r k x}

theorem joint {ι : Type} [TopologicalSpace ι] {F : ι → I → ℝ}
    (hc : ∀ t, Continuous (fun z => F z t)) (h : ∀ z, Mod r k (F z)) :
    Continuous (Function.uncurry F) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z,t⟩
  let a (w : ι × I) := |r w.2-r t|+k*|(w.2:ℝ)-t|+|F w.1 t-F z t|
  have ha : Continuous a := by
    have hf : Continuous (fun w : ι × I => F w.1 t) := (hc t).comp continuous_fst
    unfold a; fun_prop
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (g := a) (fun w => ?_) (by simpa [a] using ha.tendsto (z,t)))
  rw [Real.dist_eq]
  exact (abs_sub_le _ (F w.1 t) _).trans (add_le_add_left (h w.1 w.2 t) _)

theorem compact (r : V) (k b : ℝ) : IsCompact (Run r k b) := by
  let S := {x : I → ℝ | (∀ t, |x t| ≤ b) ∧ Mod r k x}
  have ha : IsCompact {x : I → ℝ | ∀ t, |x t| ≤ b} := by
    simp only [abs_le]
    exact isCompact_pi_infinite (s := fun _ => Icc (-b) b) (fun _ => isCompact_Icc)
  have hb : IsClosed {x : I → ℝ | Mod r k x} := by
    simp only [Mod,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun s =>
      isClosed_le (by fun_prop) continuous_const
  have hs : IsCompact S := ha.inter_right hb
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have he : Continuous (fun w : S × I => w.1.val w.2) :=
    joint (F := fun z : S => z.val) (fun t => (continuous_apply t).comp continuous_subtype_val)
      (fun z => z.property.2)
  let f : S → V := fun z => ⟨z.val,he.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ he
  have hh : Set.range f = Run r k b := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  rw [← hh]
  exact isCompact_range hc

end
end Tidal.Focus
