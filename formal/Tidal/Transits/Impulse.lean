import Tidal.Transits.Weight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage

def zone (a : Train) (i : ℕ) := Icc (incoming a i) (outgoing a i)

theorem regular (hi : Band a i) (hγ : ContinuousOn γ (zone a i)) :
    IntervalIntegrable (fun t => action a.o (γ t) t) volume (incoming a i) (outgoing a i) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hi.ordered.le]
  intro t ht
  have ha := (hi.between ht).active
  have hs := (a.o.flow t ha).hs.continuousAt.continuousWithinAt (s := zone a i)
  have hc := continuous_cos.continuousAt.comp_continuousWithinAt (hγ t ht)
  have hp := (a.o.flow t ha).hp.continuousAt.continuousWithinAt (s := zone a i)
  have hh := (a.o.dh ha).continuousAt.continuousWithinAt (s := zone a i)
  have he := (a.o.de ha).continuousAt.continuousWithinAt (s := zone a i)
  have ch := continuous_cosh.continuousAt.comp_continuousWithinAt hs
  have sh := continuous_sinh.continuousAt.comp_continuousWithinAt hs
  have ho := ch.sub (hc.mul sh)
  have hk := (cone_pos (a.o.s t) (γ t)).ne'
  have ht' := (sh.sub (hc.mul ch)).div ho hk
  have hz := (continuous_sin.continuousAt.comp_continuousWithinAt (hγ t ht)).div ho hk
  exact (he.mul (hz.pow 2)).div ((hh.const_mul 2).sub (hp.mul ht')) (gain_pos ha _).ne'

theorem integral_le (hi : Band a i)
    (hγ : ContinuousOn γ (zone a i)) (hψ : ContinuousOn ψ (zone a i))
    (h : ∀ t ∈ zone a i, sin (γ t) ≠ 0 ∧ sin (ψ t) ≠ 0 ∧
      |Taub.offset (γ t)-Taub.offset (ψ t)| ≤ d) :
    measured a i γ ≤ exp (2*d)*measured a i ψ := by
  rw [measured,measured,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hi.ordered.le (regular hi hγ) ((regular hi hψ).const_mul _)
    fun t ht => ?_
  obtain ⟨hx,hy,hh⟩ := h t ht
  exact compare (hi.between ht).active hx hy hh

theorem relative (hi : Band a i) (hx : sin x ≠ 0) (hγ : ContinuousOn γ (zone a i))
    (h : ∀ t ∈ zone a i, sin (γ t) ≠ 0 ∧ |Taub.offset (γ t)-Taub.offset x| ≤ d) :
    |measured a i γ-impulse a i x| ≤ (exp (2*d)-1)*impulse a i x := by
  have hh := integral_le (ψ := fun _ => x) hi hγ continuousOn_const
    (fun t ht => ⟨(h t ht).1,hx,(h t ht).2⟩)
  have hl := integral_le (γ := fun _ => x) hi continuousOn_const hγ
    (d := d) (fun t ht => ⟨hx,(h t ht).1,(abs_sub_comm ..).le.trans (h t ht).2⟩)
  have hd := (abs_nonneg _).trans (h _ (left_mem_Icc.mpr hi.ordered.le)).2
  have he : 1 ≤ exp (2*d) := one_le_exp_iff.mpr (by positivity)
  rw [abs_le]
  change -((exp (2*d)-1)*measured a i (fun _ => x)) ≤ _ ∧ _
  unfold Passage.impulse
  change _ ≤ measured a i γ-measured a i (fun _ => x) ∧
    measured a i γ-measured a i (fun _ => x) ≤ (exp (2*d)-1)*measured a i (fun _ => x)
  constructor
  · rcases le_total (measured a i γ) (measured a i (fun _ => x)) with h'|h'
    · linarith only [hl,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h')]
    linarith only [hh,h']
  linarith only [hh]

end
end Tidal.Transits
