import Tidal.Science.Frequency
import Tidal.Science.Common

open Set Filter Topology Real
namespace Tidal.Generic
noncomputable section
open Turn Turn.State Flux Selection Pulse Letter BianchiIX MeasureTheory
open scoped Classical ENNReal

/-! Typical starting slices, with the ordinary density coordinate n.
Every late return in the launch interval belongs to a section
of positive length at its own geometry and on its own sheet. -/

def initial (T : ℝ) (v : Screen) : State := ![T,v 0,v 1,log (v 2),v 3]
def physical (v : Screen) : Screen := ![v 0,v 1,exp (v 2),v 3]

theorem change_density {P : State → Prop} {T : ℝ} (h : ∀ᵐ s ∂volume, P (fill 0 T s)) :
    ∀ᵐ v ∂volume, 0 < v 2 → P (initial T v) := by
  have hd : Differentiable ℝ physical := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [physical] <;> fun_prop
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd.differentiableOn (ae_iff.mp h)
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro v hv
  have hp := Classical.not_imp.mp hv
  let s : Screen := ![v 0,v 1,log (v 2),v 3]
  have he : physical s = v := by
    ext i
    fin_cases i <;> simp [physical,s,exp_log hp.1]
  have hi : fill 0 T s = initial T v := by ext i; fin_cases i <;> rfl
  exact ⟨s,by simpa only [mem_ofPred_eq,hi] using hp.2,he⟩

variable {C σ : ℝ}

theorem members {F : Base → Set ℝ} (hm : MeasurableSet {z : Base × ℝ | z.2 ∈ F z.1}) :
    ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)), z.2 ∈ F z.1 → 0 < volume (F z.1) := by
  have hv : Measurable fun u => volume (F u) :=
    measurable_measure_prodMk_left (ν := volume) hm
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {z : Base × ℝ | z.2 ∈ F z.1 → 0 < volume (F z.1)} from
    by
      simp_rw [imp_iff_not_or]
      exact hm.compl.union (measurableSet_lt measurable_const (hv.comp measurable_fst)))).mpr
  refine Eventually.of_forall fun u => ?_
  by_cases hp : 0 < volume (F u)
  · exact Eventually.of_forall fun l _ => hp
  have hh : ∀ᵐ l ∂volume, l ∉ F u :=
    ae_iff.mpr (by simpa only [not_not] using! nonpos_iff_eq_zero.mp (not_lt.mp hp))
  exact hh.mono fun l hl hv => False.elim (hl hv)

theorem positive (C σ : ℝ) : ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)),
    z.2 ∈ selected C σ z.1 → 0 < volume (selected C σ z.1) := by
  have hs : MeasurableSet (side σ) := (isClosed_le continuous_const
    (continuous_const.mul ((continuous_const.mul cont_n).sub cont_h))).measurableSet
  have hm : MeasurableSet {z : Base × ℝ | z.2 ∈ selected C σ z.1} :=
    measurable_datum (((measurable_domain C).inter hs).inter
      (cont_r.measurable measurableSet_Ioo))
  exact members hm

def Population (C : ℝ) (x : State) :=
  x ∈ domain C → reading x ∈ window → Eligible C (x 0) →
    ∃ u σ l, x = datum u l ∧ Family C σ u ∧ l ∈ selected C σ u

theorem populated (C : ℝ) : ∀ᵐ s ∂volume, Population C (fill 1 0 s) := by
  have hp : MeasurePreserving unpack volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  have hs : ∀ᵐ z ∂(volume.prod volume : Measure (Base × ℝ)), Population C (datum z.1 z.2) := by
    filter_upwards [positive C 1,positive C (-1)] with z h₁ h₂ h hq he
    rcases choose_side (datum z.1 z.2) with hl|hl
    · have hm : z.2 ∈ selected C 1 z.1 := ⟨⟨h,hl⟩,hq⟩
      exact ⟨_,1,_,rfl,⟨he,Or.inl rfl,h₁ hm⟩,hm⟩
    have hm : z.2 ∈ selected C (-1) z.1 := ⟨⟨h,hl⟩,hq⟩
    exact ⟨_,-1,_,rfl,⟨he,Or.inr rfl,h₂ hm⟩,hm⟩
  filter_upwards [hp.quasiMeasurePreserving.ae
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs)] with s h
  simpa only [datum,Prod.fst_swap,Prod.snd_swap,Prod.mk.eta,MeasurableEquiv.symm_apply_apply] using h

end
end Tidal.Generic
