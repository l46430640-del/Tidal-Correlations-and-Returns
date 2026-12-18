import Tidal.Grid.Cover
import Tidal.Grid.Radix

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy MeasureTheory

def ceiling (C : ℝ) (i : ℕ) := C-2*log (rate i)
def frequency (R : ℕ) (C : ℝ) (i : ℕ) := 2*(R:ℝ)^places R (ceiling C i)

variable {R i : ℕ} {C x : ℝ}

theorem resolution (hR : 1 < R) (hC : 0 ≤ C) (i : ℕ) :
    0 < frequency R C i ∧ frequency R C i*rate i^2 ≤ 2*R*exp C := by
  obtain ⟨hr,hu⟩ := rate_mem i
  have he : 0 ≤ ceiling C i := sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos two_pos.le (log_nonpos hr.le hu)).trans hC)
  have hp : 0 < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  unfold frequency
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bounded hR he) two_pos.le) (sq_nonneg _)).trans_eq ?_⟩
  rw [ceiling,exp_sub,two_mul (log _),exp_add,exp_log hr]
  field_simp

def Clear (R : ℕ) (Z x : ℝ) (i : ℕ) :=
  1024*thin i^2 ≤ exp (-Z) ∧ ∀ a ≤ i, ∀ P : ℝ,
    |gaussMap^[a] x-P| ≤ 64*thin i^2/Q (gaussMap^[a] x) (i-a)^2 →
    ∀ d ≤ places R Z, display R d (gaussMap^[a] x) = display R d P

theorem clear (hR : 1 < R) (hC : 0 ≤ C) :
    ∀ᵐ x ∂phase, ∀ᶠ i in atTop, gaussMap^[i] x < thin i →
      ∀ Z ≤ ceiling C i, Clear R Z x i := by
  filter_upwards [avoids _ (resolution hR hC)] with x hx
  filter_upwards [hx,((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp large).eventually
    (eventually_ge_atTop (1024*exp C))] with i hi he hu Z hz
  constructor
  · have hp := (rate_mem i).1
    have ht := scale_pos i
    apply le_trans _ (exp_le_exp.mpr (neg_le_neg hz))
    rw [thin,ceiling,neg_sub,exp_sub,two_mul,exp_add,exp_log hp]
    change 1024*exp C ≤ scale i^2 at he
    field_simp
    exact he
  intro a ha P hP d hd
  have hl : 0 < log R := log_pos (by exact_mod_cast hR)
  exact fixed hR (hd.trans (Nat.ceil_mono (div_le_div_of_nonneg_right hz hl.le)))
    (hi hu a ha) hP

end
end Tidal.Grid
