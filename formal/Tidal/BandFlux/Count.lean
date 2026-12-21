import Tidal.BandFlux.Moment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def window (N : ℝ) (B : Set ℝ) : Set Screen :=
  {u | Good u ∧ u 0 ∈ Ico N (2*N) ∧ u 2 ∈ B}

theorem exact_count (hv : v ∈ layer A C) (N : ℝ) (B : Set ℝ) :
    ((dates A N B v).encard : ℝ≥0∞) = count A atZero (window N B) v := by
  have he : (fun t => coordinates (flow t (Generic.initial A v))) '' dates A N B v =
      visits A (window N B) v := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hp := nonzero hv ht
      exact ⟨⟨good ht.2.2.1 hp,ht.2.1,ht.2.2.2⟩,hv.1,t,ht.1,
        (recover ht.2.2.1 hp).symm⟩
    rintro ⟨⟨hu,ht,hb⟩,_,t,ht',hx⟩
    refine ⟨t,⟨ht',?_⟩,by dsimp; rw [hx,inverse hu]⟩
    rw [hx]
    exact ⟨ht,rfl,show reading (atZero u) ∈ B from
      (show reading (atZero u) = u 2 from congrFun (inverse hu) 2).symm ▸ hb⟩
  rw [total,← (injects A N B v (fun _ ht => nonzero hv ht)).encard_image,he]

theorem measurable_count (A N : ℝ) (hc : 1 ≤ C) (hm : MeasurableSet B) :
    Measurable ((layer A C).indicator (fun v => ((dates A N B v).encard : ℝ≥0∞))) := by
  have hg : MeasurableSet {u | Good u} :=
    ((measurable_pi_apply 1) (measurableSet_singleton _).compl).inter
      ((measurable_pi_apply 2) measurableSet_Ioo)
  have hw : MeasurableSet (window N B) := hg.inter
    (((measurable_pi_apply _) measurableSet_Ico).inter ((measurable_pi_apply _) hm))
  have he : (layer A C).indicator (fun v => ((dates A N B v).encard : ℝ≥0∞)) =
      (layer A C).indicator (count A atZero (window N B)) :=
    Set.indicator_congr fun _ hv => exact_count hv N B
  rw [he]
  exact (flux A hw (fun _ hu => hu.1)).1.indicator (measurable_layer _ hc)

theorem countflux (A : ℝ) (hc : 1 ≤ C) (hn : 2*C ≤ N) (hm : NullMeasurableSet B volume) :
    (∫⁻ v in layer A C, ((dates A N B v).encard : ℝ≥0∞)) ≤
      ENNReal.ofReal (256*C^3*log N^3)*weight B := by
  have hh := moment A hc hn (measurableSet_toMeasurable volume B)
  unfold weight at hh
  rw [Measure.restrict_congr_set hm.toMeasurable_ae_eq] at hh
  refine le_trans (lintegral_mono fun v => ENat.toENNReal_mono (encard_le_encard ?_)) hh
  exact fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1,subset_toMeasurable volume B ht.2.2.2⟩

end
end Tidal.BandFlux
