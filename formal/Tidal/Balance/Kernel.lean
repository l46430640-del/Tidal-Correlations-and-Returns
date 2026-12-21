import Tidal.Balance.Fan

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

variable {x h a b : ℝ}

private theorem interpolate (ha : a ≤ x) (hb : x < b) :
    ∃ r ≥ (0:ℝ), x = (a+b*r)/(1+r) := by
  let r := (x-a)/(b-x)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  refine ⟨r,hr,(eq_div_iff (by positivity)).mpr ?_⟩
  have : 0 < b-x := by linarith
  unfold r
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem pool_lower (hx : x ∈ Icc (0:ℝ) 0.4143) :
    0.62+0.563/(1+x) ≤ pool x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (bounds (show 2 ≤ 3+x by linarith [hx.1])).1 (by norm_num : (0:ℝ) ≤ 3))
  rcases hx.2.eq_or_lt with rfl|ht
  · norm_num [approx]
  obtain ⟨r,hr,rfl⟩ := interpolate hx.1 ht
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- A lower bound obtained by summing a constant and a telescoping
fraction over all possible first digits. -/
def floorMass (h : ℝ) := 0.62*squares h + 0.563/h

theorem series_lower (hh : 2.4142 ≤ h) : floorMass h ≤ series pool h := by
  have hp : 0 < h := by linarith
  have ht : 1 ≤ h := by linarith
  let F (i : ℕ) := 0.563/(h+i)
  have hv : HasSum (fun i => F i-F (i+1)) (0.563/h) := by
    have hi : Tendsto (fun i : ℕ => h+i) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hp.le)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have he : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.div_atTop hi
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr
      (by unfold F; gcongr; omega))]
    simp_rw [Finset.sum_range_sub']
    simpa [F] using tendsto_const_nhds (x := F 0) |>.sub he
  apply hasSum_le _ (((squares_sum ht).mul_left 0.62).add hv) (pool_law.sum ht)
  intro i
  have hh' : 2.4142 ≤ h+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pool_lower (x := 1/(h+i)) ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
      (by linarith)⟩) (by positivity))
  apply le_of_eq
  simp only [F]
  push_cast
  field_simp
  ring

theorem factor (hh : 2.4142 ≤ h) :
    1.073*squares h ≤ floorMass h ∧ (3 ≤ h → 1.09*squares h ≤ floorMass h) := by
  have hp : 0 < h := by linarith
  have hu := (bounds (show 2 ≤ h by linarith)).2
  unfold floorMass
  constructor
  · suffices 0.453*approx 4 h ≤ 0.563/h by linarith only [this,hu]
    obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le hh
    unfold approx
    field_simp
    nlinarith
  intro ha
  suffices 0.47*approx 4 h ≤ 0.563/h by linarith only [this,hu]
  obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le ha
  unfold approx
  field_simp
  nlinarith

theorem density (hx : x ∈ J) : 1.073*lift flat x ≤ lift pool x := by
  rw [lift_flat]
  have hh := (start_range hx).1
  exact (factor hh).1.trans (series_lower hh)

private theorem under (hh : 2.4142 ≤ h) :
    0.62*approx 3 h + 0.563/h ≤ floorMass h := by
  unfold floorMass
  linarith only [(bounds (show 2 ≤ h by linarith)).1]

set_option maxHeartbeats 1000000 in
theorem first_edge (hh : 2.4142 ≤ h) (hu : h ≤ 3) :
    1.0012*squares h ≤ (0.5857+1/h)*floorMass h := by
  have hp : 0 < h := by linarith
  refine (mul_le_mul_of_nonneg_left (bounds (by linarith : 2 ≤ h)).2
    (by norm_num : (0:ℝ) ≤ 1.0012)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (under hh) (by positivity)))
  rcases hu.eq_or_lt with rfl|ht
  · norm_num [approx]
  obtain ⟨r,hr,rfl⟩ := interpolate hh ht
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1000000 in
theorem high_edge (hh : 2.4142 ≤ h) (hu : h ≤ 3) :
    squares (h+1) ≤ 0.66*floorMass h := by
  refine (bounds (by linarith : 2 ≤ h+1)).2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (under hh) (by norm_num : (0:ℝ) ≤ 0.66)))
  rcases hu.eq_or_lt with rfl|ht
  · norm_num [approx]
  obtain ⟨r,hr,rfl⟩ := interpolate hh ht
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1000000 in
theorem low_edge (hh : 2.4142 ≤ h) (hu : h ≤ 3) :
    (1/4)*squares (h+0.5) ≤ 0.194*floorMass h := by
  refine (mul_le_mul_of_nonneg_left (bounds (by linarith : 2 ≤ h+0.5)).2
    (by norm_num : (0:ℝ) ≤ 1/4)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (under hh) (by norm_num)))
  rcases hu.eq_or_lt with rfl|ht
  · norm_num [approx]
  obtain ⟨r,hr,rfl⟩ := interpolate hh ht
  unfold approx
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

end
end Tidal.Balance
