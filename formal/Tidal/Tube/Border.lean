import Tidal.Tube.Window

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Every horizontal level has a uniform error budget. In particular
one may prescribe a different level at each step before choosing
the expansion, with no regularity required of the sequence. -/

def band (w δ : ℝ) : Set Pair :=
  {p | p.1 ∈ J ∧ p.2 ∈ J ∧ |F p.1 p.2-w| ≤ δ}
def border (w δ : ℝ) := band w δ ∪ band (-w) δ

variable {x y w δ : ℝ}

theorem band_meas (w δ : ℝ) : MeasurableSet (band w δ) :=
  (measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
    (measurableSet_le (continuous_abs.measurable.comp (measured.sub_const w)) measurable_const))

theorem section_bound (hd : 0 ≤ δ) (x w : ℝ) : Mixing.row (band w δ) x ≤ 4*δ := by
  rcases (Prod.mk x ⁻¹' band w δ).eq_empty_or_nonempty with h|h
  · simp [Mixing.row,h,hd]
  obtain ⟨y,hx,hy,hw⟩ := h
  have hs : Prod.mk x ⁻¹' band w δ ⊆ Icc (y-δ) (y+δ) := by
    rintro z ⟨_,hz,hz'⟩
    change |F x y-w| ≤ δ at hw
    change |F x z-w| ≤ δ at hz'
    have hh := (inverse hx hy hz).trans (show |F x z-F x y| ≤ 2*δ by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hw,abs_le.mp hz'])
    have h₁ := (le_abs_self (z-y))
    have h₂ := (neg_le_abs (z-y))
    constructor <;> linarith only [hh,h₁,h₂,hd]
  exact (measureReal_mono (μ := γ) hs).trans ((Mixing.length_bound (by linarith)).trans_eq (by ring))

theorem row_bound (hd : 0 ≤ δ) (x : ℝ) : Mixing.row (window δ) x ≤ 4*δ := by
  simpa [window,band] using section_bound hd x 0

theorem band_bound (hd : 0 ≤ δ) (w : ℝ) : invariant.real (band w δ) ≤ 4*δ := by
  rw [← Mixing.slice (band_meas w δ)]
  simpa using integral_mono (Mixing.row_int (band_meas w δ)) (integrable_const (4*δ))
    (section_bound hd · w)

theorem border_bound (hd : 0 ≤ δ) (w : ℝ) : invariant.real (border w δ) ≤ 8*δ := by
  apply (measureReal_union_le ..).trans
  linarith only [band_bound hd w,band_bound hd (-w)]

theorem avoided {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (w : ℕ → ℝ) :
    ∀ᵐ p ∂area, ∀ᶠ i in atTop, moves i i p ∉ border (w i) (d i) := by
  apply area_ac.ae_le
  apply bc (E := fun i => moves i i ⁻¹' border (w i) (d i)) (hs.mul_left 8)
  filter_upwards with i
  have hm : NullMeasurableSet (border (w i) (d i)) invariant :=
    ((band_meas (w i) (d i)).union (band_meas (-w i) (d i))).nullMeasurableSet
  rw [(Recurrence.preserve i).measure_preimage hm,← ENNReal.ofReal_toReal
    (measure_ne_top invariant _)]
  exact ENNReal.ofReal_le_ofReal (border_bound (hd i) _)

theorem edge_mem {t u : ℝ} {q : Pair} (hq : q.1 ∈ J) (hr : q.2 ∈ J)
    (h : abs (|F q.1 q.2|-t) ≤ u) : q ∈ border t u := by
  rcases le_total 0 (F q.1 q.2) with hs|hs
  · rw [abs_of_nonneg hs] at h
    exact Or.inl ⟨hq,hr,h⟩
  rw [abs_of_nonpos hs,show -F q.1 q.2-t = -(F q.1 q.2- -t) by ring,abs_neg] at h
  exact Or.inr ⟨hq,hr,h⟩

end
end Tidal.Tube
