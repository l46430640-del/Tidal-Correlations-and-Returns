import Tidal.Section.Train
import Tidal.Pulse.Epoch

open Set Filter Topology Real
namespace Tidal.Section
noncomputable section
open Turn State Flux MeasureTheory Shadow
open scoped Classical

/-! The same section gives the uniform horizon and both physical
calibrations. Normalize the constants, not the radial solution. -/

variable {x : State} {c C K : ℝ} {u : Base} {l : ℝ} {a : Train}

structure Majorant (c C K : ℝ) : Prop where
  low : 0 < c
  high : 0 < C
  energy : C ≤ 4*K
  density : 1 ≤ 8*K*c
  ratio : C ≤ 32*K*c

theorem majorant (hc : 0 < c) (hC : 0 < C) : ∃ K, Majorant c C K := by
  refine ⟨C+1/c+C/c,hc,hC,?_,?_,?_⟩
  · linarith [one_div_pos.mpr hc,div_pos hC hc]
  · field_simp; linarith [mul_pos hc hC]
  · field_simp; linarith [mul_pos hc hC]

variable (h : Majorant c C K)
include h

theorem Majorant.bounds (hx : Density c C x) : Tidal.Data.Control K x := by
  have ht := one_lt_two.trans_le hx.time
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hc := h.low
  have hC := h.high
  have hk : 0 < K := by linarith [h.energy]
  refine ⟨ht,?_,hx.energy.trans (div_le_div_of_nonneg_right h.energy hp.le),?_,fun hz => ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hx.density (by positivity))
    rw [abs_of_pos hk]
    unfold Flux.lower Section.low
    field_simp
    linarith only [h.density,hc]
  · exact hx.twist.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [h.energy]) hp.le) (by positivity))
  have he := hx.crossing hz
  refine ⟨hx.energy.trans ?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left he.speed (by positivity))
    unfold Section.low
    field_simp
    linarith only [h.ratio]
  · rw [show x 0/(2*log (x 0)^2) = Xi (x 0)/2 by unfold Xi; ring]
    exact he.side

theorem Majorant.tail (hg : ∀ t ≥ u 0, Large c C t)
    (hs : ∀ t ≥ u 0, Train.Large (4*K) (3/2) t) (hl : l ∈ E c C u)
    (ha : Selection.Launch a (Selection.datum u l)) : Pulse.Controlled a K := by
  obtain ⟨hp,hm⟩ := polynomials h.low ha hl hg
  have he : a.T 0 = u 0 := ha.T_eq
  have hq : a.Late C (3/2) := by
    refine ⟨hp.toGood,by norm_num,fun t ht => ?_⟩
    obtain ⟨hh,hw,ht,hs,he⟩ := hs t (he.ge.trans ht)
    exact ⟨hh,by linarith [h.energy],ht,hs,he⟩
  have hu : a.Late (4*K) (3/2) :=
    ⟨⟨fun i => (hp.energy i).trans h.energy,hp.speed,hp.gap,hp.lapse⟩,by norm_num,
      fun t ht => hs t (he.ge.trans ht)⟩
  have hz : a.z 0 = a.o.a := ha.zero.trans ha.start.symm
  refine ⟨⟨?_,fun t ht => (hp.positive hq (ha.start.ge.trans ht)).2,?_,?_⟩,hu,hp.separated,hm⟩
  · intro t ht
    exact (a.o.h_le (a.starts 0) (hz.le.trans ht)).trans (hu.h_le 0)
  · intro t ht
    exact hu.large _ (a.o.T_le (a.starts 0) (hz.le.trans ht))
  intro t ht
  have hv := ha.start.ge.trans ht
  have hx := h.bounds (show Density c C (flow t (Selection.datum u l)) from hl _ hv)
  rwa [path ha.start ha.chart_zero hv] at hx

theorem Majorant.prepare :
    ∀ᶠ A in atTop, ∀ u : Base, A ≤ u 0 → ∀ l ∈ E c C u, ∀ a,
      Selection.Launch a (Selection.datum u l) → Pulse.Controlled a K := by
  filter_upwards [eventually_large c C,Train.large_enough (by norm_num : (1:ℝ) ≤ 3/2)
    (by norm_num) (4*K)] with A hg hs v ht _ hl _ ha
  exact h.tail (fun _ hp => hg _ (ht.trans hp)) (fun _ hp => hs _ (ht.trans hp)) hl ha

end
end Tidal.Section
