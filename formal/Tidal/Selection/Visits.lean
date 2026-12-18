import Tidal.Selection.Lines

open Set Filter Topology Real
namespace Tidal.Selection
noncomputable section
open Turn State Flux MeasureTheory Shadow

open BianchiIX

/-! Selecting the initial partial era. Transfer of a single hitting
property suffices to obtain arbitrarily late visits to the window. -/

def window := Ioo (27/100 : ℝ) (31/100)
def Visit (y : ℝ) := ∃ k : ℕ, gaussMap^[k] y ∈ Ioo (28/100 : ℝ) (30/100)

theorem visit_ae : ∀ᵐ y ∂Tidal.phase, Visit y := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  let U := Ioo (28/100 : ℝ) (30/100)
  have hp : 0 < (gaussMeasure U).toReal := by
    have hl := log_lt_log (by norm_num : (0:ℝ)<1+28/100)
      (by norm_num : (1:ℝ)+28/100 < 1+30/100)
    rw [gaussMeasure_Ioo (by norm_num) (by norm_num) (by norm_num)]
    have h := div_pos (sub_pos.mpr hl) log_two_pos
    rwa [ENNReal.toReal_ofReal h.le]
  have h := pointwise _ _ inferInstance _ ergodic_gaussMap (U.indicator (fun _ => (1:ℝ)))
    ((integrable_const _).indicator measurableSet_Ioo)
  have hi : ∫ x, U.indicator (fun _ => (1:ℝ)) x ∂gaussMeasure =
      (gaussMeasure U).toReal := integral_indicator_one measurableSet_Ioo
  rw [hi] at h
  filter_upwards [h] with y hy
  obtain ⟨m,hm⟩ := (hy.eventually (lt_mem_nhds hp)).exists
  by_contra hn
  have he (k : ℕ) : gaussMap^[k] y ∉ U := fun hh => hn ⟨k,hh⟩
  simp [birkhoffAverage,birkhoffSum,he] at hm

variable {x : State} {C : ℝ}

theorem hit (h : x ∈ domain C) (hz : x 1 = 0) (ht : Eligible C (x 0)) (hv : Visit (angle x)) :
    ∃ v ≥ 0, flow v x 1 = 0 ∧ reading (flow v x) ∈ window := by
  obtain ⟨a,ha⟩ := launch h hz
  have hr := ht.regular h ha
  obtain ⟨k,hk⟩ := hv
  rw [← ha.angle_eq,← hr.regular.gauss_at] at hk
  let i := hr.regular.enter 0 k
  have hi := ha.start.ge.trans (a.starts i)
  refine ⟨a.z i,hi,?_⟩
  rw [path ha.start ha.chart_zero hi,read_chart]
  refine ⟨(a.chain i).left,?_⟩
  have hh := (hr.shadow i).trans_lt ((exp_le_exp.mpr
    (show -((3/2)*a.T i) ≤ -((3/2)*x 0) by
      linarith only [ha.T_eq,a.time_mono.monotone (Nat.zero_le i)])).trans_lt ht.tiny)
  change Shadow.phase a.r i ∈ Ioo (28/100 : ℝ) (30/100) at hk
  constructor <;> linarith [(abs_lt.mp hh).1,(abs_lt.mp hh).2,hk.1,hk.2]

theorem later_zero (ha : Active x) (t : ℝ) : ∃ v ≥ t, flow v x 1 = 0 := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  obtain ⟨v,hv,hz⟩ := o.zero_later (le_max_of_le_right h0.le : o.a ≤ max t 0)
  refine ⟨v,(le_max_left _ _).trans hv.le,?_⟩
  rw [path h0 he ((le_max_right ..).trans hv.le)]
  exact hz

def event (C A : ℝ) := {x : State | A ≤ x 0 ∧ x ∈ domain C ∧ reading x ∈ window}

theorem frequent (ha : Active x) (h : TypicalTail Visit x) :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ A : ℝ, ∃ t ≥ 1, flow t x 1 = 0 ∧ flow t x ∈ event C A := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun A => ?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (h.and ((diverge ha).eventually (eventually_ge_atTop A)))
  obtain ⟨v,hv,hz⟩ := later_zero ha (max b 1)
  have hb' := (le_max_left _ _).trans hv
  have hv' := (le_max_right _ _).trans hv
  obtain ⟨⟨hd,ht,hp⟩,_⟩ := hb v hb'
  obtain ⟨s,hs,hz',hw⟩ := hit hd hz ht (hp hz)
  have he := flow_add x hs (zero_le_one.trans hv')
  have hu := hb (s+v) (by linarith)
  exact ⟨s+v,by linarith,by rwa [he],hu.2,hu.1.1,by rwa [he]⟩

theorem active_witness {P : Screen → Prop} (h : ∀ᵐ s ∂volume, P s) :
    ∃ s, Active (fill 0 0 s) ∧ P s := by
  have hp := (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).measure_pos
    (U := {s : Screen | 0 < s 1}) volume ⟨fun _ => 1,(one_pos : (0:ℝ)<1)⟩
  by_contra! hn
  refine hp.ne' (measure_mono_null ?_ (ae_iff.mp h))
  intro s hs
  have he : 0 < fill 0 0 s 2 := hs
  exact hn s (add_pos_of_pos_of_nonneg (sq_pos_of_pos he) (sq_nonneg _))

theorem positive_section :
    ∃ C : ℕ, 1 ≤ (C:ℝ) ∧ ∀ A : ℝ, 0 < volume (fill 1 0 ⁻¹' event C A) := by
  by_contra! h
  have hh (C : ℕ) :
      ∀ᵐ s ∂volume, 1 ≤ (C:ℝ) → ∃ A : ℝ, ∀ t ≥ 1, flow t (fill 0 0 s) 1 = 0 →
        flow t (fill 0 0 s) ∉ event C A := by
    by_cases hc : 1 ≤ (C:ℝ)
    · obtain ⟨A,hA⟩ := h C hc
      have hz : ∀ᵐ s ∂volume, fill 1 0 s ∉ event C A :=
        ae_iff.mpr (by simpa only [not_not] using! le_zero_iff.mp hA)
      filter_upwards [later_hits (P := fun y => y ∉ event C A) 0 hz] with s hs
      exact fun _ => ⟨A,hs⟩
    simp [hc]
  obtain ⟨s,hs,ht,hall⟩ := active_witness ((transfer visit_ae 0).and (ae_all_iff.mpr hh))
  obtain ⟨C,hC,hfreq⟩ := frequent hs (ht hs)
  obtain ⟨A,hA⟩ := hall C hC
  obtain ⟨t,ht',hz,he⟩ := hfreq A
  exact hA t ht' hz he

end
end Tidal.Selection
