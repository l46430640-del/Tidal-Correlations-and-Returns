import Tidal.Tally.Change
import Tidal.Timing.Stream

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

/-- Compare any cutoff with any reference era. The slope can be
confined to an arbitrarily short interval about the entropy. -/
theorem uniform (hr : Watch.Regular S) (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ D ≥ 0, ∀ x ∈ S, ∀ n : ℕ, ∀ y, Stop K x y n → ∀ i : ℕ,
      |y-time x i-h*(((n+1:ℕ):ℝ)-i)| ≤ ε*|((n+1:ℕ):ℝ)-i|+D*log (size i) := by
  obtain ⟨B,hb,hB⟩ := difference hr (half_pos he)
  obtain ⟨D,hd,hD⟩ := shift (half_pos he) hk
  have ht := hpos
  have hl := log_two_pos
  refine ⟨B+D+(h+ε)/log 2,by positivity,fun x hx n y hs i => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (two i) (show 0 ≤ (h+ε)/log 2 by positivity)
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  have ha : |(n:ℝ)-i| ≤ |((n+1:ℕ):ℝ)-i|+1 := by
    rw [show (n:ℝ)-i = ((n+1:ℕ):ℝ)-i-1 by push_cast; ring]
    simpa only [abs_one] using abs_sub (((n+1:ℕ):ℝ)-i) 1
  rw [abs_le]
  constructor
  · have ht := (abs_le.mp (hB x hx i n)).1
    have hu := mul_le_mul_of_nonneg_left ha he.le
    have hg : ((n+1:ℕ):ℝ) = n+1 := by simp
    rw [show h*(((n+1:ℕ):ℝ)-i) = h*((n:ℝ)-i)+h by rw [hg]; ring]
    linarith only [ht,hu,hh,hD i n,hs.past]
  linarith only [hh,he,ht,(abs_le.mp (hB x hx i (n+1))).2,hD i (n+1),hs.future]

theorem clamp {u d r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hh : |u-h*d| ≤ ε*|d|+r) :
    ∃ ξ, |ξ-h| ≤ ε ∧ |u-ξ*d| ≤ r := by
  by_cases hd : d = 0
  · exact ⟨h,by simpa using hε.le,by simpa [hd] using hh⟩
  let b := u-h*d
  let c := ε*|d|
  let v := max (-c) (min c b)
  have hp : 0 ≤ c := mul_nonneg hε.le (abs_nonneg _)
  have hv : |v| ≤ c := abs_le.mpr
    ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have hu : |b-v| ≤ r := by
    change |b| ≤ c+r at hh
    rw [abs_le] at hh ⊢
    unfold v
    rcases le_total b (-c) with h₁|h₁
    · rw [max_eq_left ((min_le_right ..).trans h₁)]
      constructor <;> linarith
    rw [max_eq_right (le_min (by linarith) h₁)]
    rcases le_total b c with h₂|h₂
    · rw [min_eq_right h₂,sub_self]; exact ⟨neg_nonpos.mpr hr,hr⟩
    rw [min_eq_left h₂]
    constructor <;> linarith
  refine ⟨h+v/d,?_,?_⟩
  · rw [add_sub_cancel_left,abs_div,div_le_iff₀ (abs_pos.mpr hd)]
    exact hv
  rw [add_mul,div_mul_cancel₀ _ hd,← sub_sub]
  exact hu

end
end Tidal.Tally
