import Tidal.Summits.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
variable {A : ι → Train} {J : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}

open Panorama

theorem lip {r : ℝ} (h : 1 < r) (a : Train) (j : ℕ) :
    |(parameter r-Q a j)*(1-1/Q a j)| ≤ 2*|r-ratio a j| := by
  have hh := (shape h).ordered
  have hr := zero_lt_one.trans hh
  have hq := zero_lt_one.trans (high a j)
  have hl : 1-1/Q a j ≤ 1-1/(parameter r*Q a j) :=
    sub_le_sub_left (one_div_le_one_div_of_le hq
      (le_mul_of_one_le_left hq.le hh.le)) _
  have hn := sub_pos.mpr ((div_lt_one hq).mpr (high a j))
  have he : (parameter r-Q a j)*(1-1/(parameter r*Q a j)) = 2*(r-ratio a j) := by
    rw [mul_sub 2,← normalized h,← Passage.sum]
    field_simp
    ring
  rw [← abs_of_pos (two_pos : (0:ℝ)<2),← abs_mul,← he,abs_mul,abs_mul,abs_of_pos hn,
    abs_of_pos (hn.trans_le hl)]
  exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)

theorem invert (p : Anchor s A J m) (hf : ∀ᶠ i in s.u, 1 < f i)
    (h : Fast s b (fun i => f i-ratio (A i) (J i))) :
    Fast s b (fun i => parameter (f i)-Q (A i) (J i)) := by
  have hq := zero_lt_one.trans p.sweep.ordered
  apply Fast.cancel _ ((Read.one s).sub ((Read.one s).div p.read_q hq.ne'))
    (sub_pos.mpr ((div_lt_one hq).mpr p.sweep.ordered)).ne'
  apply smaller (h.mul (Read.two s))
  filter_upwards [hf] with i hi
  rw [abs_mul (f i-_),abs_of_pos (two_pos : (0:ℝ)<2),mul_comm _ (2:ℝ)]
  exact lip hi _ _

theorem from_mag (hf : ∀ᶠ i in s.u, 1 < f i) (hg : ∀ᶠ i in s.u, 1 < g i)
    (h : Fast s b (fun i => mag (f i)-mag (g i))) :
    Fast s b (fun i => f i-g i) := by
  apply smaller h
  filter_upwards [hf,hg] with i hi hj
  rw [mag_diff,abs_of_pos (by linarith : 0 < f i+g i)]
  linarith only [abs_nonneg (f i-g i),
    mul_le_mul_of_nonneg_right (show 2 ≤ f i+g i by linarith) (abs_nonneg (f i-g i))]

theorem from_mix (hf : ∀ᶠ i in s.u, 1 < f i) (hg : ∀ᶠ i in s.u, 1 < g i)
    (h : Fast s b (fun i => mix (f i)-mix (g i))) :
    Fast s b (fun i => f i-g i) := by
  apply smaller (h.mul (Read.two s))
  filter_upwards [hf,hg] with i hi hj
  rw [abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [lower_mix hi hj,abs_nonneg (f i-g i)]

end
end Tidal.Summits
