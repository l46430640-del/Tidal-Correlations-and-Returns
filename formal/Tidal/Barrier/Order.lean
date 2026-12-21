import Tidal.Barrier.Return

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Barrier
noncomputable section
open scoped NNReal

open Real Turn
open scoped ContDiff ENat
variable {o : Orbit} {s t u v K κ A P R e L : ℝ}
open Stability
variable {ι : Type} [Fintype ι] {U : Point → ι → ℝ}
variable {m k : ℕ} {B w : ℝ}

def high (k m : ℕ) (L : ℝ) := k+2 < m ∧ 24*L + 2*k + 6 < (m:ℝ)/2

def scale (A : ℝ) := exp (-2*A)
def radius (A : ℝ) := exp (-3*A)
def small (k : ℕ) (A : ℝ) := exp (-(2*k+4)*A)

theorem choose (k : ℕ) (L : ℝ) : ∃ m, 4 ≤ m ∧ Even m ∧ high k m L := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (k+2:ℝ) (24*L+2*k+6))
  obtain ⟨hk,hL⟩ := max_lt_iff.mp hn
  have hu : k+2 < n := by exact_mod_cast hk
  exact ⟨n+n,by omega,⟨n,rfl⟩,by omega,by rw [Nat.cast_add]; linarith⟩

theorem strict_radius (ha : 0 < A) (k : ℕ) : small k A < radius A := by
  apply exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha

theorem scale_le (ha : 0 ≤ A) : scale A ≤ exp (-A) := exp_le_exp.mpr (by linarith)

theorem radius_le (ha : 0 ≤ A) : radius A ≤ scale A := exp_le_exp.mpr (by linarith)

theorem unit (ha : 0 ≤ A) : scale A ≤ 1 :=
  (scale_le ha).trans (exp_le_one_iff.mpr (by linarith))

theorem close (hh : high k m L) (ha : 1 ≤ A) (he : 2*B ≤ exp A)
    (hw : 0 ≤ w) (hu : w ≤ exp (-A/2)) :
    2*B*w^m * exp (L*(24*A)+1) ≤ small k A := by
  have ht := mul_le_mul he (pow_le_pow_left₀ hw hu m) (pow_nonneg hw _) (exp_pos A).le
  apply le_trans (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,small,exp_le_exp]
  linarith only [ha,mul_lt_mul_of_pos_right hh.2 (by linarith : 0 < A)]

theorem improve (h : Exposure.Strip o κ K t) (hp : 0 < P) (hl : 0 ≤ L)
    (hh : high k m L) (ha : 1 ≤ Landing.clock o κ t)
    (hb : 0 ≤ B) (he : 2*B ≤ exp (Landing.clock o κ t))
    (hw : 0 ≤ w) (hu : w ≤ exp (-Landing.clock o κ t/2))
    (hc : Continuous U) (hm : ∀ s, Function.Periodic (fun y => U (s,y)) P)
    (hi : ∀ y, ‖U (start o t,y)‖ ≤ 2*B*w^m)
    (hd : ∀ p : Point, p.1 ∈ Icc (start o t) 0 → ‖U p‖ ≤ radius (Landing.clock o κ t) →
      Bound U (price o L p.1) p.1 p.2)
    (hs : s ∈ Icc (start o t) 0) (x : ℝ) :
    ‖U (s,x)‖ ≤ small k (Landing.clock o κ t) := by
  have h₀ := (propagate h hp hl (by positivity) hc hm hi hd hs x).trans (close hh ha he hw hu)
  exact (min_le_iff.mp h₀).resolve_right (strict_radius (zero_lt_one.trans_le ha) k).not_ge

end
end Tidal.Barrier
