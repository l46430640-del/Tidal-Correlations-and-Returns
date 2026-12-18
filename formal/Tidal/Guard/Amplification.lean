import Tidal.Guard.Response
import Tidal.Guard.Pole

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics Precision Cost
open scoped Matrix Classical

variable {M N : Mat} {r h e : ℝ}

private theorem ratio_shift {x y : ℂ} (hy : y ≠ 0) (hc : ‖x-y‖ ≤ h*‖y‖) :
    ‖x/y-1‖ ≤ h := by
  rw [div_sub_one hy,norm_div,div_le_iff₀ (norm_pos_iff.mpr hy)]
  exact hc

private theorem quotient (N : Mat) (hq : invariant M ≠ 0) (hf : cubic M ≠ 0) :
    ‖special N-special M‖ =
      ‖(cubic N/cubic M)^2/(invariant N/invariant M)^3-1‖*‖special M‖ := by
  rw [← norm_mul]
  change ‖6*cubic N^2/invariant N^3-6*cubic M^2/invariant M^3‖ =
    ‖_ * (6*cubic M^2/invariant M^3)‖
  congr 1
  rw [sub_mul,one_mul,div_pow,div_pow,div_div_eq_mul_div]
  by_cases hn : invariant N = 0
  · simp [hn]
  field_simp

private theorem traces (ht : 0 < ‖special M‖) : invariant M ≠ 0 ∧ cubic M ≠ 0 :=
  ⟨fun h => ht.ne' (by simp [special,show Matrix.trace (M^2) = 0 from h]),
   fun h => ht.ne' (by simp [special,show Matrix.trace (M^3) = 0 from h])⟩

private theorem Response.valid (a : Response M N r h)
    (hr : r < 1) (hp : 0 < ‖invariant M‖) :
    invariant N ≠ 0 ∧ (1-r)*max (1/16) (1-h) ≤ ‖invariant N/invariant M‖ := by
  have hh : 0 < max (1/16) (1-h) := lt_max_of_lt_left (by norm_num)
  rw [norm_div,le_div_iff₀ hp]
  exact ⟨norm_pos_iff.mp ((mul_pos (mul_pos (sub_pos.mpr hr) hh) hp).trans_le a.lower),a.lower⟩

/-- A global majorant: bounded pulses cannot contaminate the extreme tail
even when the allowed fraction depends on the pulse. -/
theorem Moments.majorant (b : Moments M) (ht : 1 ≤ ‖special M‖)
    (hr : 0 < r) (hr' : r < 1) (hd : weight (M-N) ≤ r*clearance M) :
    invariant N ≠ 0 ∧ ‖special N-special M‖ ≤ 4096000*gain r*‖special M‖ := by
  obtain ⟨hq,hf⟩ := traces (zero_lt_one.trans_le ht)
  have hp := norm_pos_iff.mpr hq
  have a := b.response hp (by norm_num : (0:ℝ) ≤ 3) (by linarith) (by linarith) hr.le hr'.le hd
  obtain ⟨hn,hl⟩ := a.valid hr' hp
  refine ⟨hn,?_⟩
  rw [quotient N hq hf]
  have hu := pole_bound hr.le hr' (by norm_num) (ratio_shift hf a.drift) (ratio_shift hq a.shift) hl
  exact mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (gain_pos hr hr').le)) (norm_nonneg _)

/-- Upper bound for every report, lower bound attained as an inequality by
a symmetric trace-free report on the boundary of the very same ball. -/
def Amplifies (M : Mat) (r e : ℝ) :=
  (∀ N, weight (M-N) ≤ r*clearance M →
    invariant N ≠ 0 ∧ ‖special N-special M‖ ≤ (1+100*e)*gain r*‖special M‖) ∧
  ∃ N, Tide N ∧ weight (M-N) = r*clearance M ∧ invariant N = (↑(1-r:ℝ):ℂ)*invariant M ∧
    (1-30*e)*gain r*‖special M‖ ≤ ‖special N-special M‖

/-- Uniform in the fraction, even if it approaches zero or one with the
pulse height. The relative error in the amplification law is O(|S|^(-1/3)). -/
theorem Moments.high (b : Moments M) (p : Tide M)
    (he : 0 < e) (he' : e ≤ 1/100) (hs : 6 ≤ e^3*‖special M‖)
    (hr : 0 ≤ r) (hr' : r < 1) : Amplifies M r e := by
  have ht : 0 < ‖special M‖ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 6) hs) (by positivity)
  obtain ⟨hq,hf⟩ := traces ht
  have hp := norm_pos_iff.mpr hq
  have hh : 10*e ≤ 1/10 := by linarith
  have hs' := hs.trans (mul_le_mul_of_nonneg_right
    (show e^3 ≤ e^2 from pow_le_pow_of_le_one he.le (by linarith) (by decide)) ht.le)
  have h (N : Mat) := b.response (N := N) hp he.le hs hs' hr hr'.le
  constructor
  · intro N hd
    have a := h N hd
    obtain ⟨hn,hl⟩ := a.valid hr' hp
    refine ⟨hn,?_⟩
    rw [quotient N hq hf,show 100*e = 10*(10*e) by ring]
    exact mul_le_mul_of_nonneg_right (pole_upper hr hr' (by positivity) hh
      (ratio_shift hf a.drift) (ratio_shift hq a.shift) hl) (norm_nonneg _)
  have hw : ‖invariant M‖ < power M := by
    refine (shadow M).lt_of_ne fun hw => ?_
    have ht' : ‖special M‖ ≤ 6 := by
      change ‖6*cubic M^2/invariant M^3‖ ≤ 6
      rw [norm_div,norm_pow,norm_mul,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity),
        hw,← square,← pow_mul,show 2*3 = 3*2 from rfl,pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cubic_bound _) _) (by norm_num)
    linarith only [hs,mul_le_mul (pow_le_of_le_one he.le (show e ≤ 1 by linarith) (by decide : 3 ≠ 0))
      ht' ht.le he.le,he']
  obtain ⟨E,hE,hD,hQ⟩ := normal p hw
  let N := M - (↑r:ℂ) • E
  have hd : weight (M-N) = r * clearance M := by
    rw [show M-N = (↑r:ℂ) • E from sub_sub_cancel ..,weight,power_smul,
      Real.sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hr,← weight,hD]
  have hn : invariant N = (↑(1-r:ℝ):ℂ)*invariant M := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    exact hQ _
  refine ⟨N,p.sub (hE.scale _),hd,hn,?_⟩
  rw [quotient N hq hf,hn,mul_div_cancel_right₀ _ hq,show 30*e = 3*(10*e) by ring]
  exact mul_le_mul_of_nonneg_right
    (pole_lower hr hr' (by positivity) hh (ratio_shift hf (h N hd.le).drift)) (norm_nonneg _)

end
end Tidal.Guard
