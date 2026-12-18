import Tidal.Tube.Rim

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Both kinds of sections are intervals. Only the late variable
is globally monotone; the early one is monotone on the needed side. -/

def window (t : ℝ) : Set Pair := {p | p.1 ∈ J ∧ p.2 ∈ J ∧ |F p.1 p.2| ≤ t}
def probability (t : ℝ) := invariant.real (window t)

variable {x y z t : ℝ}

theorem measured : Measurable (fun p : Pair => F p.1 p.2) := by
  unfold F P E Calibration.residual root hit era
  fun_prop

theorem window_meas (t : ℝ) : MeasurableSet (window t) :=
  (measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
    (measurableSet_le (continuous_abs.measurable.comp measured) measurable_const))

theorem horizontal (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
    (h : x ≤ y) (he : E z ≤ P y) : F y z ≤ F x z :=
  ordered (E_gt hz) he (P_mono hx hy h)

theorem connected (ht : t ≤ 1) : Mixing.Connected (window t) := by
  refine ⟨window_meas t,fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2.1⟩,
    fun x => ⟨?_⟩,fun z => ⟨?_⟩⟩
  · intro y hy z hz a ha
    obtain ⟨hx,hy,h₁⟩ := (show x ∈ J ∧ y ∈ J ∧ |F x y| ≤ t from hy)
    obtain ⟨_,hz,h₂⟩ := (show x ∈ J ∧ z ∈ J ∧ |F x z| ≤ t from hz)
    have hv := ordConnected_Ioo.out hy hz ha
    refine ⟨hx,hv,abs_le.mpr ?_⟩
    have h₃ := vertical hx hy hv ha.1
    have h₄ := vertical hx hv hz ha.2
    constructor <;> linarith only [h₃,h₄,ha.1,ha.2,abs_le.mp h₁,abs_le.mp h₂]
  intro x hx y hy a ha
  obtain ⟨hx,hz,h₁⟩ := (show x ∈ J ∧ z ∈ J ∧ |F x z| ≤ t from hx)
  obtain ⟨hy,_,h₂⟩ := (show y ∈ J ∧ z ∈ J ∧ |F y z| ≤ t from hy)
  have hv := ordConnected_Ioo.out hx hy ha
  have hh : E z ≤ P y :=
    (together (by linarith [P_ge hy]) (E_gt hz) (h₂.trans ht)).1
  exact ⟨hv,hz,abs_le.mpr ⟨(abs_le.mp h₂).1.trans (horizontal hv hy hz ha.2 hh),
    (horizontal hx hv hz ha.1 (hh.trans (P_mono hv hy ha.2))).trans (abs_le.mp h₁).2⟩⟩

theorem mass (t : ℝ) : probability t = ∫ x, Mixing.row (window t) x ∂γ :=
  (Mixing.slice (window_meas t)).symm

end
end Tidal.Tube
