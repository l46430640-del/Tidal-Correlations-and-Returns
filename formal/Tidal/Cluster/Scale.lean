import Tidal.Grid.Cover
import Tidal.Echo.Resolution
import Tidal.Section.Volume

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def mesh (x : ℝ) (n : ℕ) := 1/Q x n^2

theorem positive (x : ℝ) (n : ℕ) : 0 < mesh x n :=
  one_div_pos.mpr (sq_pos_of_pos (Q_pos ..))

theorem cancel (x : ℝ) (n : ℕ) : mesh x n*Q x n^2 = 1 :=
  one_div_mul_cancel (sq_pos_of_pos (Q_pos ..)).ne'

variable {n a : ℕ} {x y : ℝ}

theorem gain (hx : Point x) (hy : Point y) (ha : Agree a x y) :
    Q x a^2*|x-y| ≤ |gaussMap^[a] x-gaussMap^[a] y| ∧
    |gaussMap^[a] x-gaussMap^[a] y| ≤ 4*Q x a^2*|x-y| := by
  simpa only [Watch.time,two_mul,exp_add,exp_log (Q_pos ..),sq] using
    Watch.expansion_bounds hx hy ha

theorem shrink (x : ℝ) (ha : a ≤ n) :
    Q x a^2 ≤ 2*(1/2:ℝ)^(n-a)*Q x n^2 := by
  have he (i : ℕ) : log (Q x i^2) = Watch.time x i := by
    rw [log_pow,Nat.cast_ofNat,Watch.time]
  rw [← log_le_log_iff (sq_pos_of_pos (Q_pos ..))
    (mul_pos (by positivity) (sq_pos_of_pos (Q_pos ..))),
    log_mul (by positivity) (sq_pos_of_pos (Q_pos ..)).ne',he,he,
    log_mul two_ne_zero (by positivity),log_pow,log_div one_ne_zero two_ne_zero,
    log_one,Nat.cast_sub ha]
  linarith only [Echo.gain x ha]

theorem early (x : ℝ) (ha : a ≤ n) :
    mesh x n*Q x a^2 ≤ 2*(1/2:ℝ)^(n-a) := by
  rw [mesh,one_div,inv_mul_eq_div,div_le_iff₀ (sq_pos_of_pos (Q_pos ..))]
  exact shrink x ha

theorem mesh_bound (x : ℝ) (n : ℕ) : mesh x n ≤ 2*(1/2:ℝ)^n := by
  simpa [Q,gaussDenoms] using early x (Nat.zero_le n)

theorem sum_sq (x : ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n+1), Q x a^2 ≤ 4*Q x n^2 := by
  refine (Finset.sum_le_sum (s := Finset.range (n+1))
    (fun a ha => shrink x (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))).trans ?_
  have h : ∑ a ∈ Finset.range (n+1), (1/2:ℝ)^(n-a) ≤ 2 :=
    (Finset.sum_range_reflect (fun i => (1/2:ℝ)^i) (n+1)).trans_le (Grid.geometric n)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem matchAt (hy : Point y) :
    y ∈ cyl x n ↔ Agree n x y := by
  constructor
  · exact fun h => same_word.mpr (hy.eq_word h).symm
  intro h
  unfold cyl
  rw [same_word.mp h]
  exact hy.mem _

end
end Tidal.Cluster
