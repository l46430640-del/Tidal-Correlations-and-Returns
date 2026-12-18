import Tidal.Spelling.Match
import Tidal.Scale.Branch

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Subsequence (letter)
open Scale (D D_pos)

variable {x y z : ℝ} {n : ℕ}

def recip (x : ℝ) (n : ℕ) := 1/gaussMap^[n] x

def scale (x : ℝ) (n : ℕ) (z : ℝ) :=
  recip z n * Q x n + (gaussDenoms (digits x) n).2

theorem scale_pos (x : ℝ) (n : ℕ) (hy : Point y) : 0 < scale x n y :=
  add_pos_of_pos_of_nonneg (mul_pos (one_div_pos.mpr (hy.iter n).1.1) (Q_pos ..))
    (gaussDenoms_bounds (digits x) n).2.1

theorem reciprocal_gap (hy : Point y) (hz : Point z) (ha : y ∈ cyl x n) (hb : z ∈ cyl x n) :
    |y-z| * (scale x n y * scale x n z) = |recip y n-recip z n| := by
  let u := gaussMap^[n] y
  let v := gaussMap^[n] z
  have hu : 0 < u := (hy.iter n).1.1
  have hv : 0 < v := (hz.iter n).1.1
  have hd := congrArg abs (Scale.prefix_difference x n hu.le hv.le)
  have hh {w : ℝ} (hw : Point w) (hc : w ∈ cyl x n) :
      Crossover.branch x n (gaussMap^[n] w) = w := by
    change gaussWord (word x n).val _ = w
    rw [← hw.eq_word hc,hw.prefix]
  rw [hh hy ha,hh hz hb,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,
    abs_of_pos (mul_pos (D_pos _ _ hu.le) (D_pos _ _ hv.le)),abs_sub_comm z] at hd
  have he := (eq_div_iff (mul_pos (D_pos _ _ hu.le) (D_pos _ _ hv.le)).ne').mp hd
  have hs (t : ℝ) (ht : 0 < gaussMap^[n] t) :
      scale x n t = recip t n * D x n (gaussMap^[n] t) := by
    unfold scale D recip gaussDenom Q
    field_simp
  rw [hs y hu,hs z hv,recip,recip,show 1/u-1/v = (v-u)/(u*v) by field_simp,
    abs_div,abs_of_pos (mul_pos hu hv),← he]
  dsimp only [u,v]
  ring

theorem within_exit (hy : Point y) (hz : Point z) (ha : y ∈ cyl x n) (hb : z ∈ cyl x n)
    (hd : digit y n = digit z n) :
    |y-z| * (scale x n y * scale x n z) = |gaussMap^[n+1] y-gaussMap^[n+1] z| := by
  rw [reciprocal_gap hy hz ha hb,recip,recip,hy.reciprocal,hz.reciprocal,hd,add_sub_add_left_eq_sub]

end
end Tidal.Spelling
