import Tidal.Cluster.Lane

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {v : ℕ → Bool} {σ d δ x y : ℝ} {s q n : ℕ} {C : Set ℝ}

theorem bound (hx : Point x) (n : ℕ) :
    digit x n*gaussMap^[n] x < 1 ∧ 1 < ((digit x n:ℝ)+1)*gaussMap^[n] x := by
  have hh := (hx.iter (n+1)).1
  have hp := (hx.iter n).1.1
  rw [← lt_div_iff₀ hp,← div_lt_iff₀ hp,hx.reciprocal]
  constructor <;> linarith only [hh.1,hh.2]

theorem Lane.bounds (h : Lane v s q d δ C) (hs : Streak.Sign σ)
    (hd : Streak.side σ n = 1) (hx : Point x)
    (hv : 5 ≤ digit x n) (hy : y ∈ fan x n C) :
    σ*(y-x) ∈ Icc (mesh x n/256) (mesh x n) := by
  obtain ⟨hp,ha,hc⟩ := hy
  have h₁ := (bound hx n).1
  have h₂ := mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ digit x n by exact_mod_cast hv)
    (hx.iter n).1.1.le
  have hg : 1/64 < Streak.side σ n*(gaussMap^[n] y-gaussMap^[n] x) := by
    rw [hd]
    linarith only [h₁,h₂,(h.center hp hc).1.1]
  have hh : 1/64 < |gaussMap^[n] x-gaussMap^[n] y| := by
    rw [hd] at hg
    linarith only [hg,neg_le_abs (gaussMap^[n] x-gaussMap^[n] y)]
  have he : σ*(y-x) = |x-y| := by
    have hb : 0 ≤ σ*(y-x) := by
      by_contra! hu
      have hr := Streak.monotone hp hx ha.symm hs (by linarith only [hu])
      linarith only [hg,hr]
    rw [← abs_of_nonneg hb,abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,
      one_mul,abs_sub_comm]
  rw [he]
  refine ⟨?_,(Watch.diameter hx hp ha).trans (len_bounds x n).2⟩
  rw [mesh,div_le_iff₀ (by norm_num),div_le_iff₀ (sq_pos_of_pos (Q_pos ..))]
  linarith only [hh,(gain hx hp ha).2]

end
end Tidal.Cluster
