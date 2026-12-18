import Tidal.Scale.Clock

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y A σ ε : ℝ} {l m : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}

/-- Midpoint of the continued fraction interval read from n counts. -/
def midpoint (r : ℕ → ℕ) (n : ℕ) :=
  let w := (List.range n).map r
  (gaussWord w 0 + gaussWord w 1)/2

def value (r s : ℕ → ℕ) (n : ℕ) :=
  |coord (midpoint s n) - coord (midpoint r n)|

theorem finite {r s : ℕ → ℕ} (h : ∀ i < n, r i = s i) : midpoint r n = midpoint s n := by
  have he : (List.range n).map r = (List.range n).map s := by
    exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
  simp only [midpoint,he]

theorem midpoint_eq (hx : Point x) (n : ℕ) :
    midpoint (digit x) n = (branch x n 0 + branch x n 1)/2 := by
  have he : digitPrefix (digits x) n = (List.range n).map (digit x) := by
    exact List.map_congr_left (fun i _ => hx.nat_digit i)
  rw [midpoint,branch,he]

theorem center (hx : Point x) (n : ℕ) :
    6*|coord (midpoint (digit x) n) - coord x| ≤ len x n := by
  rw [midpoint_eq hx]
  have ha : branch x n 0 ∈ Icc (0:ℝ) 1 :=
    gaussWord_mem_unit _ (word x n).property.2 ⟨le_rfl,zero_le_one⟩
  have hb : branch x n 1 ∈ Icc (0:ℝ) 1 :=
    gaussWord_mem_unit _ (word x n).property.2 ⟨zero_le_one,le_rfl⟩
  have hc : (branch x n 0 + branch x n 1)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  have hd : |(branch x n 0 + branch x n 1)/2 - x| ≤ len x n / 2 := by
    obtain ⟨hl,hr⟩ := margins hx n
    have ht := endpoint x n
    rcases neg_one_pow_eq_or ℝ n with e|e <;> rw [e] at ht hl hr <;>
      rw [abs_le] <;> constructor <;> linarith [len_pos x (n+2)]
  linarith only [(coord_bounds hc (Ioo_subset_Icc_self hx.1)).1,hd]

theorem comparison (hx : Point x) (hy : Point y) (hd : digit x n ≠ digit y n) (k : ℕ) :
    9*2^k*abs (value (digit x) (digit y) (n+3+k) - |coord y-coord x|) ≤ |x-y| := by
  let i := n+3+k
  let X := coord (midpoint (digit x) i)
  let Y := coord (midpoint (digit y) i)
  have hb : 6 * abs (|Y-X| - |coord y-coord x|) ≤ len x i + len y i := by
    have ht := abs_abs_sub_abs_le_abs_sub (Y-X) (coord y-coord x)
    rw [show Y-X-(coord y-coord x) = (Y-coord y)-(X-coord x) by ring] at ht
    have hu := ht.trans (abs_sub (Y-coord y) (X-coord x))
    have hx' : 6*|X-coord x| ≤ len x i := center hx i
    have hy' : 6*|Y-coord y| ≤ len y i := center hy i
    linarith only [hu,hx',hy']
  have hq := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^k)
  rw [mul_add] at hq
  change 9*2^k*abs (|Y-X| - |coord y-coord x|) ≤ _
  have hd' : 2^k*len x i + 2^k*len y i ≤ len x (n+3) + len y (n+3) :=
    add_le_add (decay ..) (decay ..)
  linarith only [hq,hd',protected_sum hx hy hd]

def tolerance (A : ℝ) (k : ℕ) := error A + 4*(1+error A)/(9*2^k)

theorem Calibrated.recover (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E)
    (hd : digit (f l) n ≠ digit (f m) n) (k : ℕ) :
    abs (value (digit (f l)) (digit (f m)) (n+3+k) - |m-l|) ≤ tolerance A k * |m-l| := by
  have he := h.absolute hl hm
  have hx := (h.2.2 _ hl).1
  have hy := (h.2.2 _ hm).1
  have ha := (coord_bounds (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx.1)).2
  refine (abs_sub_le _ |coord (f m)-coord (f l)| _).trans ?_
  rw [tolerance,add_mul,add_comm (error A * _)]
  refine add_le_add ?_ he
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  apply (comparison hx hy hd k).trans
  rw [abs_sub_comm (f l)]
  linarith only [ha,(abs_le.mp he).2]

theorem half (h : error A ≤ 1/32) (k : ℕ) : tolerance A k < 1/2 := by
  rw [tolerance,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  linarith only [hp,h,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)]

theorem limit (A : ℝ) : Tendsto (tolerance A) atTop (𝓝 (error A)) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_mul_atTop
    (show (0:ℝ)<9 by norm_num)
  simpa using! (ht.const_div_atTop (4*(1+error A))).const_add (error A)

end
end Tidal.Scale
