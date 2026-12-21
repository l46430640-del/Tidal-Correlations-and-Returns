import Tidal.Passage.Peaks
import Tidal.Rotate.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Panorama
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}

/-- Estimate of Hⱼ/vⱼ from a single measurement. -/
structure Estimate (a : Train) (i : ℕ) (x : ℝ) : Prop where
  large : 1 < x
  close : |x-ratio a i| ≤ 30*err a i*ratio a i

theorem crossing (a : Train) (i : ℕ) : Estimate a i (ratio a i) := by
  have hu := one a i
  exact ⟨hu,by rw [sub_self,abs_zero]; have := err_pos a i; have := zero_lt_one.trans hu; positivity⟩

def fromBalance (b : ℝ) := √(1+3*b)/2

theorem balance (hb : 1 < b) : 1 < fromBalance b ∧ mag (fromBalance b) = b := by
  have hu : 0 < 1+3*b := by linarith
  rw [fromBalance,mag,div_pow,sq_sqrt hu.le]
  constructor
  · rw [lt_div_iff₀ two_pos]
    apply lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _)
    rw [sq_sqrt hu.le]
    linarith
  ring

def fromInvariant (b : ℝ) := (3*b+√((3*b)^2+16))/4

theorem invariant (hb : 0 < b) : 1 < fromInvariant b ∧ mix (fromInvariant b) = b := by
  have hu : 4 < √((3*b)^2+16) := by
    apply lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    linarith only [sq_pos_of_pos hb]
  have hl : 1 < fromInvariant b := by unfold fromInvariant; linarith
  refine ⟨hl,?_⟩
  have h1 := zero_lt_one.trans hl
  rw [mix]
  field_simp
  unfold fromInvariant
  nlinarith only [sq_sqrt (by positivity : 0 ≤ (3*b)^2+16)]

theorem lower_mix (hx : 1 < x) (hy : 1 < y) : 2/3 * |x-y| ≤ |mix x-mix y| := by
  have h₁ := zero_lt_one.trans hx
  have h₂ := zero_lt_one.trans hy
  rw [show mix x-mix y = 2/3*(1+1/(x*y))*(x-y) by unfold mix; field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)/3*(1+1/(x*y)))]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)

theorem measured (p : Peak a i t θ) :
    Estimate a i (fromBalance (Optics.balance (observation a.o t θ))) ∧
    Estimate a i (fromInvariant (quotient (Rigidity.scalar a.o (t,θ)))) := by
  obtain ⟨hl,he⟩ := balance (peak_balance p.active p.tilt_zero).1
  have hi : 0 < quotient (Rigidity.scalar a.o (t,θ)) :=
    div_pos (neg_pos.mpr (peak_negative p.active p.tilt_zero)) (abs_pos.mpr p.measurable)
  obtain ⟨hl',he'⟩ := invariant hi
  refine ⟨⟨hl,?_⟩,⟨hl',?_⟩⟩
  · have hh := p.normal
    rw [← he,magnetic_eq,mag_diff,abs_of_pos (by linarith only [hl,one a i] :
      0 < fromBalance (Optics.balance (observation a.o t θ))+ratio a i)] at hh
    have hr := zero_lt_one.trans (one a i)
    have hp := zero_lt_one.trans hl
    have hd := err_pos a i
    apply le_of_mul_le_mul_right _ hr
    linarith only [hh,mul_nonneg (abs_nonneg (fromBalance (Optics.balance
      (observation a.o t θ))-ratio a i)) hp.le,mul_pos hd (sq_pos_of_pos hr)]
  have hh := p.invariant
  rw [← he',Passage.scalar_eq] at hh
  linarith only [lower_mix hl' (one a i),hh]

end
end Tidal.Panorama
