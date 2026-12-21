import Tidal.Kinetic.Test
import Tidal.Kinetic.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

/-- The same trial violates the integral and endpoint claims for
any larger coefficient. The frequency and the initial area are one. -/
theorem Critical.counter (h : Critical q) (hc : q^2 < c) (hr : Trial o ε)
    (he : 16*ε ≤ 1) (hb : (104+16*c)*ε < c-q^2) :
    work o c 0 (last q) < 0 ∧
    (1-c+c*(o.R (last q)/o.R 0)^2)*o.amp (last q) < o.amp 0 := by
  have hp := (sq_nonneg q).trans hc.le
  have ht := h.interval
  constructor
  · obtain ⟨F,hF,hd⟩ := primitive hr.init.le c
    have hh := h.violate (F := F) hr.pos hb fun t hu => by
      refine ⟨_,(hd _ hu.1).1,?_⟩
      simpa only [zero_mul,add_zero,density] using
        hr.upper he (Icc_subset_Icc_right ht.2 hu) hp (b := 0) zero_le_one
    rwa [hF,(hd _ ht.1.le).2] at hh
  · have hh := h.violate (F := fun t => Kinetic.excess o c 0 t/2) hr.pos hb (by
      intro t hu
      refine ⟨_,(gain_deriv (hr.domain hu.1) c 0).div_const 2,?_⟩
      refine le_trans ?_ (hr.upper he (Icc_subset_Icc_right ht.2 hu) hp
        (show 1-c ≤ 1 by linarith))
      rw [hr.area,Orbit.e]
      exact le_of_eq (by ring))
    have hu := o.rpos (hr.domain ht.1.le)
    have hv := o.rpos hr.init.le
    unfold Kinetic.excess at hh
    rw [show o.e 0 = o.R 0^2*o.amp 0 by rw [Orbit.amp,mul_div_cancel₀ _ (by positivity)],
        show o.e (last q) = o.R (last q)^2*o.amp (last q) by
          rw [Orbit.amp,mul_div_cancel₀ _ (by positivity)]] at hh
    field_simp
    linarith only [hh]

def shares (c : ℝ) := ∀ (o : Orbit) (t u : ℝ), o.a ≤ t → o.s t = 0 → t ≤ u →
  0 ≤ work o c t u

def gains (c : ℝ) := ∀ (o : Orbit) (t u : ℝ), o.a ≤ t → o.s t = 0 → t ≤ u →
  o.amp t ≤ (1-c+c*(o.R u/o.R t)^2)*o.amp u

theorem Critical.sharp (h : Critical q) :
    IsGreatest {c | shares c} (q^2) ∧ IsGreatest {c | gains c} (q^2) := by
  have he {c : ℝ} (hc : q^2 < c) : ¬ shares c ∧ ¬ gains c := by
    have hp := (sq_nonneg q).trans_lt hc
    let ε := (c-q^2)/(208+32*c)
    have he : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
    have hd : ε*(208+32*c) = c-q^2 := div_mul_cancel₀ _ (by positivity)
    have hq : 16*ε ≤ 1 := by
      unfold ε
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg q,hp]
    obtain ⟨o,ho⟩ := trial he
    obtain ⟨hw,hg⟩ := h.counter hc ho hq (by linarith only [hd,hc])
    exact ⟨fun hm => hw.not_ge (hm o 0 _ ho.init.le ho.zero h.interval.1.le),
      fun hm => hg.not_ge (hm o 0 _ ho.init.le ho.zero h.interval.1.le)⟩
  exact ⟨⟨fun _ _ _ => h.share,fun _ hc => le_of_not_gt fun hv => (he hv).1 hc⟩,
    ⟨fun _ _ _ => h.growth,fun _ hc => le_of_not_gt fun hv => (he hv).2 hc⟩⟩

theorem optimal : ∃! q, Critical q := by
  obtain ⟨q,hq,_⟩ := critical
  refine ⟨q,hq,fun x hx => ?_⟩
  exact (sq_eq_sq₀ hx.pos.le hq.pos.le).mp (hx.sharp.1.unique hq.sharp.1)

end
end Tidal.Kinetic
