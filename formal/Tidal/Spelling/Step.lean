import Tidal.Spelling.Match
import Tidal.Alternation.Overlap

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

open Alternation (squares approx)

variable {a b x : ℝ}

theorem threshold :
    median ∈ Icc (41421/100000:ℝ) (4143/10000) ∧ 7071/10000 ≤ 1/(1+median) := by
  have hh := Fluctuation.mark.1
  rw [le_div_iff₀ (by positivity : 0 < 1+median)]
  unfold median
  have hv := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨Alternation.cut_range,by nlinarith [sqrt_nonneg (2:ℝ)]⟩

theorem first_peak : peak 1 = median := by
  have he := Alternation.base_score (by simp [Mixing.I] : (0:ℝ) ∈ Mixing.I)
  rw [Alternation.length (Alternation.stroke_meas _),zero_mul,add_zero,div_one,
    div_left_inj' (by positivity : (2:ℝ)*log 2 ≠ 0),Alternation.stroke_eq] at he
  rw [exact_peak]
  exact he

def slices (a b : ℝ) :=
  ⋃ i : ℕ, Icc (1/(2+b+i)) (1/(2+a+i))

theorem slice_size (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (slices a b) ≤ ENNReal.ofReal ((b-a)/2*(approx 4 (2+a)+approx 4 (2+b))) := by
  have hb := ha.trans hab
  have hp : 0 ≤ (b-a)/2 := by linarith
  have hs := ((Alternation.squares_sum (show 1 ≤ 2+a by linarith)).add
    (Alternation.squares_sum (show 1 ≤ 2+b by linarith))).mul_left ((b-a)/2)
  refine (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun i : ℕ => show volume (Icc (1/(2+b+i)) (1/(2+a+i))) ≤
      ENNReal.ofReal ((b-a)/2*(1/(2+a+i)^2+1/(2+b+i)^2)) from ?_)).trans ?_)
  · rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    rw [show 1/(2+a+i)-1/(2+b+i) = (b-a)*(1/(2+a+i)*(1/(2+b+i))) by field_simp; ring]
    have ht (u v : ℝ) : (b-a)*(u*v) ≤ (b-a)/2*(u^2+v^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (u-v))]
    simpa only [div_pow,one_pow] using ht (1/(2+a+i)) (1/(2+b+i))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable,hs.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add (Alternation.bounds (by linarith)).2 (Alternation.bounds (by linarith)).2) hp)

private theorem slice_mem (hx : Point x) (he : x < median)
    (ha' : 0 ≤ a) (ha : a ≤ gaussMap x) (hb : gaussMap x ≤ b) : x ∈ slices a b := by
  have hv : 1/x = digit x 0 + gaussMap x := hx.reciprocal 0
  have ht := one_div_lt_one_div_of_lt hx.1.1 he
  rw [Fluctuation.mark.2.2,hv] at ht
  have hh : (1:ℝ) < digit x 0 := by
    have hi : gaussMap x < 1 := (hx.iter 1).1.2
    linarith only [ht,hi,Fluctuation.mark.1]
  have hh' : 1 < digit x 0 := by exact_mod_cast hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ digit x 0 by omega)
  rw [hi,Nat.cast_add,Nat.cast_ofNat] at hv
  refine mem_iUnion.mpr ⟨i,?_⟩
  have hp : 0 < 1/x := one_div_pos.mpr hx.1.1
  have hh : 0 < 2+a+i := by positivity
  change x ∈ Icc (1/(2+b+i)) (1/(2+a+i))
  rw [← one_div_one_div x]
  exact ⟨one_div_le_one_div_of_le hp (by linarith),one_div_le_one_div_of_le hh (by linarith)⟩

/-- After the first one in 101, only two intervals are available.
Bound their inverse lengths by trapezoids in the tail coordinate. -/
theorem second_peak : peak 2 ≤ 1/6 := by
  have he : phase (spell alternating 3) ≤
      phase (slices (41421/100000) (1/2) ∪ slices (7071/10000) 1) := by
    refine measure_mono_ae ?_
    filter_upwards [point_ae] with x hx h
    have h₀ : x < median := of_decide_eq_true (h 0 (by decide))
    have h₁ : median ≤ gaussMap x := le_of_not_gt (fun hh =>
      Bool.false_ne_true ((h 1 (by decide)).symm.trans (decide_eq_true hh)))
    rcases le_or_gt (gaussMap x) (1/2) with hl|hl
    · exact .inl (slice_mem hx h₀ (by norm_num) (threshold.1.1.trans h₁) hl)
    have h₂ : gaussMap (gaussMap x) < median := of_decide_eq_true (h 2 (by decide))
    have hd : 1/gaussMap x = digit x 1 + gaussMap (gaussMap x) := hx.reciprocal 1
    have ht := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) hl
    have hi : (digit x 1:ℝ) < 2 := by
      have hr : 0 < gaussMap (gaussMap x) := (hx.iter 2).1.1
      linarith
    have hi' : digit x 1 < 2 := by exact_mod_cast hi
    have hl' : (digit x 1:ℝ) ≤ 1 := by exact_mod_cast (show digit x 1 ≤ 1 by omega)
    refine .inr (slice_mem hx h₀ (by norm_num) (threshold.2.trans ?_) (hx.iter 1).1.2.le)
    conv_rhs => rw [← one_div_one_div (gaussMap x)]
    exact one_div_le_one_div_of_le (one_div_pos.mpr (hx.iter 1).1.1) (by linarith)
  have hu := (he.trans (Measure.restrict_apply_le _ _)).trans ((measure_union_le ..).trans (add_le_add
    (slice_size (a := 41421/100000) (by norm_num) (by norm_num))
    (slice_size (a := 7071/10000) (by norm_num) (by norm_num))))
  rw [exact_peak,mass,measureReal_def]
  apply (ENNReal.toReal_le_of_le_ofReal (by norm_num))
  refine hu.trans ?_
  rw [← ENNReal.ofReal_add (by norm_num [approx]) (by norm_num [approx])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [approx])

theorem next_peak (k : ℕ) :
    peak (k+1) ≤ median*peak k ∧ peak k ≤ 59/20*peak (k+1) := by
  constructor
  · cases k with
    | zero => rw [zero_add,first_peak,empty,mul_one]
    | succ k =>
      have hu := (Alternation.overlap 1 k).2
      rw [Nat.add_comm 1] at hu
      refine hu.trans (mul_le_mul_of_nonneg_right ?_ (peak_pos _).le)
      rw [div_le_iff₀ Fluctuation.mark.1]
      nlinarith only [second_peak,threshold.1.1]
  have h := (Alternation.calibrated (k+1)).1
  rw [Nat.cast_succ,mul_add,mul_one,exp_add] at h
  linarith only [(Alternation.calibrated k).2,h,
    mul_le_mul_of_nonneg_left Alternation.exponent.1 (exp_pos (-rate*k)).le,exp_pos (-rate*k)]

end
end Tidal.Spelling
