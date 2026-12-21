import Tidal.Slices.Sheet

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


theorem positive (C D σ : ℝ) : ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)),
    z.2 ∈ range C D z.1 σ → 0 < volume (range C D z.1 σ) := by
  apply Generic.members (F := fun u => range C D u σ)
  have hs : MeasurableSet (side σ) := (isClosed_le continuous_const
    (continuous_const.mul ((continuous_const.mul cont_n).sub cont_h))).measurableSet
  exact measurable_datum ((((measurable_domain C).inter hs).inter
    (cont_r.measurable measurableSet_Ioo)).inter
    ((smooth 20).continuous.measurable (measurable_domain D)))

def Present (C D : ℝ) (x : State) :=
  x ∈ domain C → reading x ∈ window → shift 20 x ∈ domain D →
    ∃ u σ l, x = datum u l ∧ (σ = 1 ∨ σ = -1) ∧ l ∈ range C D u σ ∧
      0 < volume (range C D u σ)

theorem present (C D : ℝ) : ∀ᵐ s ∂volume, Present C D (fill 1 0 s) := by
  have hp : MeasurePreserving unpack volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  have hs : ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)), Present C D (datum z.1 z.2) := by
    filter_upwards [positive C D 1,positive C D (-1)] with z h₁ h₂ h hq he
    rcases choose_side (datum z.1 z.2) with hl|hl
    · have hm : z.2 ∈ range C D z.1 1 := ⟨⟨⟨h,hl⟩,hq⟩,he⟩
      exact ⟨_,1,_,rfl,Or.inl rfl,hm,h₁ hm⟩
    have hm : z.2 ∈ range C D z.1 (-1) := ⟨⟨⟨h,hl⟩,hq⟩,he⟩
    exact ⟨_,-1,_,rfl,Or.inr rfl,hm,h₂ hm⟩
  filter_upwards [hp.quasiMeasurePreserving.ae
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)] with s h
  simpa only [datum,Prod.fst_swap,Prod.snd_swap,Prod.mk.eta,MeasurableEquiv.symm_apply_apply] using h

theorem active (ha : Active x) (s : ℝ) : Active (shift s x) := by
  unfold Active Turn.State.j at *
  rw [area,show shift s x 2 = exp (-s)*x 2 by rfl,show shift s x 1 = x 1 by rfl,
    mul_assoc,mul_pow,mul_pow,← mul_add]
  exact mul_pos (by positivity) ha

theorem future (ha : Active x) (h : Typical (shift 20 x)) :
    ∃ D : ℕ, ∀ᶠ t in atTop, shift 20 (flow t x) ∈ domain D := by
  have hi := active ha 20
  obtain ⟨D,hD,hk⟩ := flow_tail h hi
  refine ⟨D,?_⟩
  have hd : Tendsto (fun t : ℝ => t/exp (-20)) atTop atTop :=
    tendsto_id.atTop_div_const (exp_pos _)
  filter_upwards [hd.eventually (of_tail hi hD hk),eventually_ge_atTop (0:ℝ)] with t ht ht'
  rwa [action _ (div_nonneg ht' (exp_pos _).le),mul_div_cancel₀ _ (exp_pos _).ne'] at ht

end
end Tidal.Slices
