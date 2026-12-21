import Tidal.Tube.Deletions
import Tidal.Tube.Volume

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! The resolution can be chosen after examining the two finite
records. Uniformity here is in the absolute tolerance, not a
relative error estimate for rare events. -/

open Letter

variable {x y A C A' C' : ℝ} {s t : Ranks.Alignment}
variable (b : Logbook A C x) (c : Logbook A' C' y)

def fraction (s t : Ranks.Alignment) (n : ℕ) (u : ℝ) := accepted b c s t (fun _ => u) n

theorem fraction_mono (s t : Ranks.Alignment) (n : ℕ) : Monotone (fraction b c s t n) := by
  intro u v h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  unfold decision
  split
  next h' => rw [if_pos (h'.trans h)]
  split <;> norm_num

theorem fraction_le (s t : Ranks.Alignment) (n : ℕ) (u : ℝ) :
    fraction b c s t n u ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i ∈ Finset.range (s n).card, (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => by unfold decision; split <;> norm_num
    _ = _ := by simp

theorem uniform (p : PairData x y) (hs : Matching s t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ≥ 0, |fraction b c s t n u-probability u| < ε := by
  obtain ⟨M,hM⟩ := (probability_high.eventually_const_lt
    (show 1-ε/2 < 1 by linarith)).exists
  have ht := (fixed b c p hs M).eventually_const_lt (show 1-ε < probability M by linarith)
  let h := ε/20
  have hh : 0 < h := by unfold h; positivity
  have hg : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (⌊M/h⌋₊+2),
      |fraction b c s t n (j*h)-probability (j*h)| < h := by
    apply (Finset.eventually_all _).mpr
    intro j _
    simp only [← Real.dist_eq]
    exact (Metric.tendsto_nhds.mp (fixed b c p hs (j*h))) h hh
  filter_upwards [hg,ht] with n hn hm u hu
  have hf := fraction_mono b c s t n
  change 1-ε < fraction b c s t n M at hm
  rcases le_total M u with hmu|hmu
  · rw [abs_lt]
    constructor <;> linarith only [hM,hm,probability_mono hmu,probability_le_one u,
      hf hmu,fraction_le b c s t n u,hε]
  let j := ⌊u/h⌋₊
  have hj : j ≤ ⌊M/h⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hmu hh.le)
  have ha : (j:ℝ)*h ≤ u := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hu hh.le))
  have hb : u ≤ ((j+1:ℕ):ℝ)*h := by
    rw [Nat.cast_succ]
    exact ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)).le
  have hl := (abs_lt.mp (hn j (Finset.mem_range.mpr (by omega)))).1
  have hr := (abs_lt.mp (hn (j+1) (Finset.mem_range.mpr (by omega)))).2
  have h₁ := distribution_diff u (j*h)
  have h₂ := distribution_diff ((j+1:ℕ)*h) u
  rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h₂
  have h₃ := hf hb
  rw [Nat.cast_succ] at h₂ hb hr h₃
  rw [abs_lt]
  have h₄ : 20*h = ε := by unfold h; ring
  constructor <;> linarith only [hl,hr,h₁,h₂,h₃,h₄,hε,hf ha,ha,hb]

end
end Tidal.Tube
