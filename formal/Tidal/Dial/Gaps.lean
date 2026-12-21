import Tidal.Dial.Radii
import Tidal.Plateau.Forecast

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

theorem from_roots (M : Mat) (hi : Dial.I M ≠ 0) (hj : Dial.J M ≠ 0) :
    Dial.q M = Tilt.spread (Pencil.index (Dial.I M) (Dial.J M)) := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  rw [Tilt.spread_eq hs.toSplit hi hj (hs.lower.trans hs.upper),max_eq_right hs.upper,
    min_eq_right hs.lower,Dial.q,(Dial.ordered hs).1,(Dial.ordered hs).2,
    ← div_pow,sqrt_sq (by positivity)]

theorem same_shape (M : Mat) (h : special M ≠ 0) :
    Dial.q M = Tilt.spread (special M) := by
  have he : special M = Pencil.index (Dial.I M) (Dial.J M) := by
    rw [special,Pencil.index,Dial.I,Dial.J,div_pow,div_pow]
    ring
  rw [he] at h ⊢
  have hi : Dial.I M ≠ 0 := fun hh => h (by simp [Pencil.index,hh])
  have hj : Dial.J M ≠ 0 := fun hh => h (by simp [Pencil.index,hh])
  exact from_roots M hi hj

theorem shape_regular (M : Mat) (hq : 1 < Dial.q M) : special M ≠ 0 := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  have hl := (Dial.ordered hs).1
  have hh := (Dial.ordered hs).2
  have hj : Dial.J M ≠ 0 := by
    intro hj
    have hz : Spectral.Root (Dial.I M) (Dial.J M) 0 := by simp [Spectral.Root,hj]
    have hv : ‖v‖ = 0 := by
      rcases hs.roots.mp hz with h|h|h
      · simpa [← h] using hs.lower
      · simp [← h]
      simpa [← h] using hs.lower.trans hs.upper
    norm_num [Dial.q,hl,hv] at hq
  have hi : Dial.I M ≠ 0 := by
    intro hi
    have hr (z : ℂ) (hz : Spectral.Root (Dial.I M) (Dial.J M) z) : ‖z‖^3 = ‖Dial.J M‖ := by
      rw [Spectral.Root,hi,zero_mul,sub_zero] at hz
      rw [← norm_pow,sub_eq_zero.mp hz]
    have h := (hr w hs.right).trans (hr v hs.mid).symm
    have he : ‖w‖ = ‖v‖ := by
      by_contra hn
      exact (pow_lt_pow_left₀ ((hs.lower.trans hs.upper).lt_of_ne (Ne.symm hn))
        (norm_nonneg _) (by decide : 3 ≠ 0)).ne h.symm
    rw [Dial.q,hh,hl,he] at hq
    by_cases h₀ : ‖v‖ = 0
    · norm_num [h₀] at hq
    simp [h₀] at hq
  norm_num [Dial.I,Dial.J] at hi hj
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hj)) (pow_ne_zero _ hi)

/-! The gap sum avoids subtracting the two nearly equal large
Frobenius powers when computing the absolute tolerance. -/

def gapSum (M : Mat) :=
  (Dial.large M-Dial.middle M)^2 + (Dial.middle M-Dial.small M)^2 +
    (Dial.large M-Dial.small M)^2

theorem middle_sorted (M : Mat) (hq : 1 < Dial.q M) {u v w : ℂ}
    (hs : Spectral.Sorted (Dial.I M) (Dial.J M) u v w) : Dial.middle M = ‖u‖^2 := by
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num [Dial.q,(Dial.ordered hs).1] at hq
  have hw := (norm_pos_iff.mpr hv).trans_le (hs.lower.trans hs.upper)
  rw [Dial.middle,(Dial.ordered hs).1,(Dial.ordered hs).2,← hs.prod,norm_mul,norm_mul]
  have := norm_pos_iff.mpr hv
  field_simp

theorem gaps_sorted (M : Mat) {u v w : ℂ}
    (hs : Spectral.Sorted (Dial.I M) (Dial.J M) u v w) :
    ‖Precision.invariant M‖^2 =
      2*((‖w‖^2-‖u‖^2)^2 + (‖u‖^2-‖v‖^2)^2 + (‖w‖^2-‖v‖^2)^2) := by
  have hu : u = -(v+w) := by linear_combination hs.sum
  have he : Precision.invariant M = 2*(v*v+v*w+w*w) := by
    rw [← mul_div_cancel₀ (Precision.invariant M) (two_ne_zero : (2:ℂ) ≠ 0)]
    change 2*Dial.I M = _
    rw [← hs.pair,hu]
    ring
  rw [hu,he]
  simp only [norm_neg,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem gaps (M : Mat) (hq : 1 < Dial.q M) :
    ‖Precision.invariant M‖^2 = 2*gapSum M := by
  obtain ⟨u,v,w,hs⟩ := Spectral.sorted (Dial.I M) (Dial.J M)
  rw [gapSum,middle_sorted M hq hs,(Dial.ordered hs).1,(Dial.ordered hs).2]
  exact gaps_sorted _ hs

def distance (M : Mat) :=
  √(gapSum M/(Optics.power M + √(Optics.power M^2-2*gapSum M)))

theorem gap_clearance (M : Mat) {c : ℝ} (hc : ‖Precision.invariant M‖^2 = 2*c) :
    √(c/(Optics.power M + √(Optics.power M^2-2*c))) = Cost.clearance M := by
  have hi := norm_nonneg (Precision.invariant M)
  have hp := hi.trans (Precision.shadow M)
  have hn : 0 ≤ Precision.slack M := sqrt_nonneg _
  have hs : Precision.slack M ^ 2 = Optics.power M^2-‖Precision.invariant M‖^2 :=
    sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hi (Precision.shadow M) 2))
  rw [← hc,← Precision.slack,← sqrt_sq (Cost.clearance_nonneg M),Cost.clearance_sq]
  congr 1
  rcases hp.eq_or_lt with hh|hh
  · have hq := hi.antisymm ((Precision.shadow M).trans hh.ge)
    rw [← hq,← hh] at hs
    rw [← hq] at hc
    have : Precision.slack M = 0 := by nlinarith
    rw [← hh,this,show c = 0 by linarith]
    norm_num
  rw [div_eq_iff (by positivity : Optics.power M + Precision.slack M ≠ 0)]
  linear_combination hs/2 - hc/2

theorem distance_eq (M : Mat) (hq : 1 < Dial.q M) : distance M = Cost.clearance M :=
  gap_clearance _ (gaps M hq)

def fromGaps (N : Mat) := Snapshot.budget 0 (log (distance N)/2)

theorem Logbook.Range.congr {A C x : ℝ} {b : Logbook A C x} {r m f g : ℕ → ℝ}
    (h : b.Range r m) (hr : r =ᶠ[atTop] f) (hm : m =ᶠ[atTop] g) :
    b.Range f g := by
  refine Logbook.range ⟨?_,h.scale.2.congr' ?_⟩
    ⟨⟨?_,?_⟩,h.forecast.bits.congr' ?_,h.forecast.lengths.congr' ?_,?_⟩
  · intro K hK
    filter_upwards [h.scale.1 K hK,hm] with i hi he using he ▸ hi
  · exact hm.mono fun _ he => by simp only [he]
  · filter_upwards [h.forecast.forecasts.1,hr,hm] with i hi h₁ h₂
    rwa [← h₁,← h₂]
  · filter_upwards [h.forecast.forecasts.2,hr,hm] with i hi h₁ h₂
    rwa [← h₁,← h₂]
  · filter_upwards [hr,hm] with i h₁ h₂
    rw [h₁,h₂]
  · filter_upwards [hr,hm] with i h₁ h₂
    rw [h₁,h₂]
  filter_upwards [h.forecast.compare,hr,hm] with i hi h₁ h₂
  rwa [← h₁,← h₂]

end
end Tidal.Letter
