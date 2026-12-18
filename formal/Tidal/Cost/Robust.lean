import Tidal.Cost.Geodesic

open Set Filter Topology Real
namespace Tidal.Cost
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data Flux

variable {ι : Type} {l : Filter ι} {s : Scale ι} {b : Train}
  {t : ι → ℝ} {j : ι → ℕ} {C δ : ℝ} {p : ℝ → Plane} {a : Mark}
variable {o : Orbit} {V M : ι → Mat}

theorem Resolves.scale {W : Mat} {T Z E : ℝ} (h : Resolves W T Z E)
    {c : ℂ} (hc : c ≠ 0) : Resolves (c • W) T Z (E + |log ‖c‖|) := by
  have hp := norm_pos_iff.mpr hc
  have hw : weight (c • W) = ‖c‖ * weight W := by
    rw [Optics.weight,Precision.power_smul,sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
    rfl
  have hd : clearance (c • W) = ‖c‖ * clearance W := by
    rw [clearance,(Precision.scale hc W).exactRadius,hw,mul_left_comm,clearance]
  have ha := h.clock
  have hb := h.field
  rw [area,abs_le] at ha
  rw [twist,abs_le] at hb
  have he := abs_le.mp (le_refl |log ‖c‖|)
  refine ⟨hd.symm ▸ mul_pos hp h.valid,?_,?_⟩
  · rw [area,hd,log_mul hp.ne' h.valid.ne',abs_le]
    constructor <;> linarith only [ha.1,ha.2,he.1,he.2]
  rw [twist,hd,hw,log_mul hp.ne' h.valid.ne',
    log_mul hp.ne' (h.valid.trans_le (clearance_le W)).ne',abs_le]
  constructor <;> linarith only [hb.1,hb.2,he.1,he.2]

/-- Uniform recovery on increasingly large fractions of the open ball.
For any fixed exponent the excluded relative margin can be as small as
a negative power of area time. -/
theorem Reads.robust (h : Reads l o t M) (ht : Tendsto (fun i => o.T (t i)) l atTop)
    {c : ℂ} (hc : c ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K > 0, ∀ᶠ i in l, let T := o.T (t i)
      ∀ N : Mat, weight (N - c • M i) ≤ (1 - T ^ (-a))*clearance (c • M i) →
        Resolves N T (log (o.φ (t i))) (K*log T) := by
  obtain ⟨J,hJ,hj⟩ := h
  refine ⟨J+|log ‖c‖|+2*a,by positivity,?_⟩
  filter_upwards [hj,ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with i hi he h₀
  let T := o.T (t i)
  have hp : 0 < T := zero_lt_one.trans_le he
  have hu : (1-T ^ (-a)) ∈ Ico (0:ℝ) 1 := by
    refine ⟨sub_nonneg.mpr ?_,sub_lt_self 1 (rpow_pos_of_pos hp _)⟩
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le he (neg_nonpos.mpr ha)
  intro T' N hn
  have hq := (hi.scale hc).noise hu hn
  rw [sub_sub_cancel,log_rpow hp] at hq
  have hx : J*log T + |log ‖c‖| - 2*(-a*log T) ≤ (J+|log ‖c‖|+2*a)*log T := by
    have hb : 1 ≤ log T := h₀
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (log ‖c‖))]
  exact ⟨hq.valid,hq.clock.trans hx,hq.field.trans hx⟩

end
end Tidal.Cost
