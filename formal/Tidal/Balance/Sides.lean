import Tidal.Balance.Slice

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Spelling (threshold)
open Subsequence (firstYes)

/-- The two orientations that expose an initial segment in the
coordinate t/(1+p*t). -/
def Side (p d q z : ℝ) (f : ℝ → ℝ) :=
  (p = 0 ∧ d = 1.0012 ∧ q = 0.5857 ∧ z = 0.06 ∧ f = pool) ∨
  (p = 1 ∧ d = 0.660792 ∧ q = 0.4142 ∧ z = 0.025 ∧ f = row 1)

variable {p d q z x r h a : ℝ} {f : ℝ → ℝ}

theorem lower_side : Side 0 1.0012 0.5857 0.06 pool := .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem upper_side : Side 1 0.660792 0.4142 0.025 (row 1) := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Side.basic (hc : Side p d q z f) :
    p ∈ I ∧ 0 < d ∧ 0 < q ∧ 0 < z ∧ Law f := by
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    norm_num [I,pool_law,row_law]

private theorem after (hh : 2.4142 ≤ h) (ha : h+1 ≤ a)
    (hr : 1/a < r) (hd : 0 < d) (hq : 0 < q)
    (hi : d*(h-0.44) ≤ (q*(h+0.5)+0.85)*z) (hz : 0 < z) :
    d*squares a ≤ (q+r)*(z*squares h) := by
  have h1 : 0 < h-0.44 := by linarith
  have h2 : 0 < a-0.5 := by linarith
  have h3 : 0 < a := by linarith
  have h5 : 0 < r := lt_trans (by positivity) hr
  have h6 : 0.85 ≤ r*(a-0.5) := by
    apply le_trans (b := 1/a*(a-0.5))
    · rw [div_mul_eq_mul_div,le_div_iff₀ h3]
      linarith
    exact mul_le_mul_of_nonneg_right hr.le h2.le
  apply (mul_le_mul_of_nonneg_left (coarse (by linarith : 2 ≤ a)).2 hd.le).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (coarse (by linarith : 2 ≤ h)).1 hz.le) (by positivity))
  have hv : q*(h+0.5)+0.85 ≤ (q+r)*(a-0.5) := by
    nlinarith only [h6,mul_le_mul_of_nonneg_left ha hq.le]
  have he := hi.trans (mul_le_mul_of_nonneg_right hv hz.le)
  field_simp
  linarith only [he]

theorem Side.later (hc : Side p d q z f) (hx : x ∈ J)
    (ha : start x+p+1 ≤ a) (hr : 1/a < r) :
    d*squares a ≤ (q+r)*lift f x := by
  have hh := start_range hx
  have hz := hc.basic
  have ht : 0 < a := by linarith [hh.1,hz.1.1]
  have hu : 0 < q+r := add_pos hz.2.2.1 (lt_trans (by positivity) hr)
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have hi := density hx
    rw [lift_flat] at hi
    rw [add_zero] at ha
    exact (after (z := 1.073) hh.1 ha hr hz.2.1 hz.2.2.1 (by linarith [hh.2]) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hi hu.le)
  rw [← ray_one,lift_ray (by simp [I]) hx,← one_mul (squares (start x+1))]
  exact after (by linarith [hh.1]) ha hr hz.2.1 hz.2.2.1 (by linarith [hh.2]) one_pos

theorem Side.above (hc : Side p d q z f) (hx : x ∈ J) (ht : median < x)
    (hr : 1/(start x+p) < r) :
    d*squares (start x+p) ≤ (q+r)*lift f x := by
  have hh := (start_range hx).1
  have hu : start x ≤ 3 := by
    norm_num [start,firstYes,ht.not_ge]
    linarith [hx.2]
  have h₀ := hc.basic.2.2.2.2.lift.pos x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right hr.le q) h₀)
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [add_zero]
    have : 0 < start x := by linarith
    exact (first_edge hh hu).trans (mul_le_mul_of_nonneg_left (series_lower hh) (by positivity))
  rw [← ray_one,lift_ray (by simp [I]) hx]
  apply mul_le_mul_of_nonneg_right _ (squares_pos (by linarith)).le
  have hi := one_div_le_one_div_of_le (by linarith : 0 < start x+1)
    (show start x+1 ≤ 4 by linarith)
  linarith

theorem Side.below (hc : Side p d q z f) (hx : x ∈ J) (ht : x < median) :
    d*squares (start x+p) ≤ (q+1/(3+p))*lift f x ∧
    lift f x ≤ z*(3+p)^2 ∧ z ≤ d*(1/(start x+p)^2) := by
  have hh : start x = 3+x := by norm_num [start,firstYes,ht.le]
  have hs : 3 ≤ start x := by linarith [hx.1]
  have hu := (start_range hx).2
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [add_zero]
    have hi := (factor (by linarith : 2.4142 ≤ start x)).2 hs
    have hl : floorMass (start x) ≤ lift pool x := series_lower (by linarith : 2.4142 ≤ start x)
    have hp := squares_pos (by linarith : 2 ≤ start x)
    have hv : lift pool x ≤ 1.19*squares (start x) := by
      apply hasSum_le _ (pool_law.sum (by linarith)) ((squares_sum (by linarith : 1 ≤ start x)).mul_left _)
      intro i
      have he : pool (1/(start x+i)) ≤ 1.19 := by
        have hb := (bounds (by norm_num : (2:ℝ) ≤ 3)).2
        norm_num [approx] at hb
        unfold pool bank
        linarith only [hb,squares_anti (by norm_num : (1:ℝ) ≤ 3)
          (le_add_of_nonneg_right (show 0 ≤ 1/(start x+i) by positivity))]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    refine ⟨by linarith,?_,?_⟩
    · have h1 := (coarse (by linarith : 2 ≤ start x)).2
      have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.5)
        (show 2.5 ≤ start x-0.5 by linarith)
      linarith
    field_simp
    nlinarith
  rw [← ray_one,lift_ray (by simp [I]) hx]
  have hp := squares_pos (by linarith : 2 ≤ start x+1)
  have ha := (coarse (by linarith : 2 ≤ start x+1)).2
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3.5)
    (show 3.5 ≤ start x+1-0.5 by linarith)
  refine ⟨by linarith,by linarith,?_⟩
  field_simp
  nlinarith

end
end Tidal.Balance
