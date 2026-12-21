import Tidal.Volterra.Terminal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Volterra
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Trajectory P} {X : Trajectory E}
  {U : Set (P × E)} {f : P × E → E}


variable {z : E} {a : ℝ → P} {x y : ℝ → E} {r σ : ℝ → ℝ} {t : ℝ}

variable [CompleteSpace E] {Λ : E →L[ℝ] E →L[ℝ] ℝ} {H : P × E → ℝ}
  {Φ : E → ℝ → E} {A : E → ℝ → ℝ} {M : E → E} {B : E → ℝ} {d : P}

def reverseTime (σ : ℝ → ℝ) (t : ℝ) := 1-σ t

omit [NormedSpace ℝ P] in
theorem Solves.descend (s : Solves p U f z X) (h : Clock σ r) (hf : ContinuousOn f U) :
    Runs (extend p ∘ reverseTime σ) (-r) U f (X 1) (extend X ∘ reverseTime σ) := by
  have hc : ContinuousOn (reverseTime σ) (Ici 0) := continuousOn_const.sub h.regular
  refine ⟨?_,(continuous_extend X).comp_continuousOn hc,
    fun t _ => s.1 (projIcc _ _ zero_le_one _),?_⟩
  · rw [Function.comp_apply,reverseTime,h.start,sub_zero]; exact extend_eq X 1
  intro t ht
  let Y := transform p f X
  have hd : HasDerivAt (reverseTime σ) (-r t) t := (h.speed t ht).const_sub 1
  have hg := ((derivative Y _).scomp t hd).const_add z
  have he : extend Y (reverseTime σ t) = f ((extend p ∘ reverseTime σ) t,
      (extend X ∘ reverseTime σ) t) :=
    transform_apply hf s.1 (projIcc _ _ zero_le_one _)
  rw [he] at hg
  apply hg.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
  intro u hu
  have hs := h.range (ht.trans hu)
  have hu' : reverseTime σ u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩
  exact (congrArg (fun Z : Trajectory E => extend Z (reverseTime σ u)) s.formula).trans
    (congrArg (z+·) (extend_eq (integral Y) ⟨_,hu'⟩))

theorem Evolution.unique {w : E} (j : Evolution Λ a r U H f Φ A) (h : Clock σ r)
    (hd : Tendsto a atTop (𝓝 d)) (hm : ∀ y, Tendsto (Φ y) atTop (𝓝 (M y)))
    (hz : (d,M z) ∈ U) (he : M z = M w) : z = w := by
  obtain ⟨p,hp,hu⟩ := h.compactify j.coefficients hd
  have hk : EqOn (extend p ∘ σ) a (Ici 0) := fun t ht => hu t ht
  have g := j.generated
  obtain ⟨X,hx,ex,_⟩ := (j.orbits z).finish h g.field.continuousOn hk (hm z) (hp.symm ▸ hz)
  obtain ⟨Y,hy,ey,_⟩ := (j.orbits w).finish h g.field.continuousOn hk (hm w)
    (hp.symm ▸ he ▸ hz)
  have hh := hy.descend h g.field.continuousOn
  rw [ey,← he,← ex] at hh
  have hc : ContinuousOn (reverseTime σ) (Ici 0) := continuousOn_const.sub h.regular
  have hf := (hx.descend h g.field.continuousOn).unique hh
    ((continuous_extend _).comp_continuousOn hc) h.continuous.neg g.regular g.field
  have ht : Tendsto (reverseTime σ) atTop (𝓝 0) := by
    have ht := h.limit.const_sub 1
    rw [sub_self] at ht
    exact ht
  have hv := tendsto_nhds_unique_of_eventuallyEq
    (((continuous_extend X).tendsto 0).comp ht) (((continuous_extend Y).tendsto 0).comp ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hf ht)
  rw [show extend X 0 = X 0 from extend_eq _ 0,show extend Y 0 = Y 0 from extend_eq _ 0] at hv
  exact hx.start.symm.trans (hv.trans hy.start)

end
end Tidal.Volterra
