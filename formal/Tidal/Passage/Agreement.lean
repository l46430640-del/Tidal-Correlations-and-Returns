import Tidal.Passage.Amplitude

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i : ℕ} {t θ : ℝ} {o : Orbit}

def product (o : Orbit) (t θ : ℝ) :=
  (3*Optics.balance (observation o t θ)+1)*acceleration o t θ

theorem Peak.electric_check (h : Peak a i t θ) :
    |(3*Optics.balance (observation a.o t θ)+1)*curvature a.o t θ-2| ≤ 6*err a i := by
  have he := h.wave
  have hp := a.o.hpos h.active
  rw [curvature,reading h.active h.tilt_zero,(peak_balance h.active h.tilt_zero).2,
    show ∀ (A E H : ℝ), 0 < E → 0 < H →
      (3*(A/(3*E^2))+1)*(E/(2*H^2))-2 = (A-(4*H^2*E-E^2))/(2*E*H^2) by
        intro A E H he hp; field_simp; ring]
  · rw [abs_div,abs_of_pos (by positivity : 0 < 2*a.o.e t*a.o.h t^2),
      div_le_iff₀ (by positivity)]
    linarith only [h.even_error]
  · exact he
  · exact hp

theorem Peak.agreement (h : Peak a i t θ) : |product a.o t θ-2| ≤ 8*err a i := by
  have he := h.wave
  have hp := a.o.hpos h.active
  have hi := h.electric_check
  have hj := h.sq_j
  rw [curvature,reading h.active h.tilt_zero] at hi
  let b := 3*Optics.balance (observation a.o t θ)+1
  have hv : |b*(a.o.e t/(2*a.o.h t^2))-2| * (a.o.p t^2) ≤
      6*err a i*a.o.e t := mul_le_mul hi (le_add_of_nonneg_right (sq_nonneg _))
        (sq_nonneg _) (by have := err_pos a i; positivity)
  rw [← abs_of_nonneg (sq_nonneg (a.o.p t)),← abs_mul] at hv
  rw [product,acceleration,(axial_rate h.active h.tilt_zero).2.2,
    ← mul_le_mul_iff_left₀ he,← abs_of_pos he, ← abs_mul]
  have hg : (b*(a.o.p t^2/(2*a.o.h t^2))-2)*a.o.e t =
      (b*(a.o.e t/(2*a.o.h t^2))-2)*a.o.p t^2-2*a.o.j t^2 := by
    unfold Orbit.e
    ring
  rw [abs_of_pos he,hg,abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,hj,sq_nonneg (a.o.j t)]

theorem agreement (a : Train) {time angle : ℕ → ℝ}
    (hp : ∀ᶠ i in atTop, Peak a i (time i) (angle i)) :
    Tendsto (fun i => product a.o (time i) (angle i)) atTop (𝓝 2) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (vanishing a).const_mul 8
  rw [mul_zero] at hh
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hp.mono fun _ h => by rw [Real.dist_eq]; exact h.agreement) hh

end
end Tidal.Passage
