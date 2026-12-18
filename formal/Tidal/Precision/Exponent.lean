import Tidal.Precision.Crossing

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix

variable {ι : Type} {s : Scale ι} {M : ι → Mat} {u : ι → ℝ} {D : s.K}

def Gstar (M : Mat) := (result M (early M)).G

namespace Model
variable (p : Model s M u D)
include p

theorem inverse : Read s (fun i => 1 / Gstar (M i)) 0 := by
  have h := p.gain
  have ht := (p.boost.pow 2).div h one_ne_zero
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at ht
  refine ht.congr ?_
  filter_upwards [p.fast] with i hi
  rw [← div_div,div_self (pow_ne_zero _ hi.ne')]
  rfl

theorem rescaled : Read s (fun i => radius (M i) * Gstar (M i)^2) D := by
  have ht := p.limit.mul (p.gain.pow 2)
  rw [one_pow,mul_one] at ht
  refine ht.congr ?_
  filter_upwards [p.fast] with i hi
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by rfl,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hi.ne')]
  rfl

theorem positive_pair : ∀ᶠ i in s.u, 0 < radius (M i) ∧ 0 < Gstar (M i) := by
  filter_upwards [p.rescaled.positive p.positive,p.gain.positive one_pos] with i hr hg
  exact ⟨pos_of_mul_pos_left hr (sq_nonneg _),pos_of_mul_pos_right hg (sq_nonneg _)⟩

theorem budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in s.u, 0 < radius (M i) ∧ 1 < Gstar (M i) ∧
      |log (radius (M i)) + 2*log (Gstar (M i))| ≤ ε*log (Gstar (M i)) := by
  obtain ⟨c,hc,hb⟩ := small_iff.mp p.inverse
  have hd := mul_pos hε hc
  filter_upwards [p.positive_pair,hb,p.rescaled.ratio p.positive.ne' _ hd,
      p.rescaled.finite _ hd,s.top.eventually (eventually_gt_atTop 0)] with i hp hi hl hu ht
  obtain ⟨hr,hg⟩ := hp
  have hm := mul_pos hc ht
  rw [abs_of_pos (one_div_pos.mpr hg),one_div,exp_neg,inv_le_inv₀ hg (exp_pos _)] at hi
  have hh : c*s.height i ≤ log (Gstar (M i)) := (le_log_iff_exp_le hg).mpr hi
  have he := mul_le_mul_of_nonneg_left hh hε.le
  have hv := mul_pos hr (sq_pos_of_pos hg)
  rw [abs_of_pos hv,← lt_log_iff_exp_lt hv,log_mul hr.ne' (pow_ne_zero _ hg.ne'),log_pow,
    Nat.cast_ofNat] at hl
  rw [abs_of_pos hv,← log_le_iff_le_exp hv,log_mul hr.ne' (pow_ne_zero _ hg.ne'),log_pow,
    Nat.cast_ofNat] at hu
  exact ⟨hr,one_lt_exp_iff.mpr hm |>.trans_le hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Model

end
end Tidal.Precision
