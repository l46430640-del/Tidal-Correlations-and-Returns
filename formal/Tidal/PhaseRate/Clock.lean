import Tidal.PhaseRate.Weights
import Tidal.WordEnergy.Eras

open Set Filter Topology Metric MeasureTheory
namespace Tidal.PhaseRate
noncomputable section
open scoped NNReal

open Shadow Real
variable {a : Train} {j : ℕ → ℕ} {C x t u : ℝ}

def allowance (a : Train) (i : ℕ) := 18*width (a.T i)
def stepError (a : Train) (i : ℕ) :=
  base a.H a.r (i+1) - base a.H a.r i + 2*log (1+Shadow.phase a.r (i+1))

variable (h : Timing.Chain a x j C)
include h

theorem drop (i : ℕ) : width (a.T (i+1)) ≤ width (a.T i)/2 := by
  obtain ⟨ht,_,hu,_⟩ := h.late.sizes i
  exact half (late h i) (h.late.spacing i ht hu)

theorem accuracy (i : ℕ) :
    |Shadow.phase a.r i - a.r i| ≤ width (a.T i) :=
  error a.observed (E := width ∘ a.T) (fun v => (positive (h.time_gt v)).le)
    (fun v => by simp only [Function.comp_apply]; linarith only [(weights h v).1,drop h v]) i

theorem gain_cost (i : ℕ) :
    |log (a.H (i+1)) - log (a.H i) - log (gain (Shadow.phase a.r i))| ≤
      allowance a i - allowance a (i+1) := by
  apply (energy_step (a.vpos i) (a.vlt i) (a.vlt (i+1)) (h.late.bound i) (closed a.r i)).2.trans
  have hp : |Shadow.phase a.r i - Turn.phaseR (a.H i) (a.v i)| ≤ width (a.T i) :=
    accuracy h i
  unfold allowance
  linarith only [hp,(weights h i).2,drop h i]

theorem adjacent (i : ℕ) :
    |stepError a i| ≤ allowance a i - allowance a (i+1) := by
  have h₁ := gain_cost h i
  rw [Sharp.log_inverse (closed _ _).1 (recurrence a.r i)] at h₁
  unfold stepError base
  convert h₁ using 2
  ring

theorem whole (i : ℕ) : Summable (fun k => |stepError a (i+k)|) ∧
    ∑' k, |stepError a (i+k)| ≤ allowance a i := by
  have hd (n : ℕ) : ∑ k ∈ Finset.range n, |stepError a (i+k)| ≤
      allowance a i - allowance a (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      linarith only [ih,adjacent h (i+n)]
  have hh (n : ℕ) := (hd n).trans (sub_le_self _ (show 0 ≤ allowance a (i+n) from
    mul_nonneg (by norm_num) (positive (h.time_gt _)).le))
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) hh,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hh⟩

theorem era (i : ℕ) :
    |base a.H a.r (j (i+1)+1) - base a.H a.r (j i+1) - 2*log (WordEnergy.tail x i)| ≤
      allowance a (j i+1) - allowance a (j (i+1)+1) := by
  have he := WordEnergy.entrances h i 1
  rw [h.late.regular.enter_succ] at he
  change h.late.regular.next (j i+1) = _ at he
  have hb := h.late.regular.era_clock (gain_cost h) (j i+1)
  rw [he,h.at_next] at hb
  exact hb

theorem bit (hx : Generic.Standard x) (i : ℕ) :
    WordEnergy.OneBit (WordEnergy.excess x a j i)
      (fun k => allowance a (j (i+k)+1)) (WordEnergy.offset (WordEnergy.tail x i)) := by
  refine WordEnergy.words h hx (gain_cost h)
    (fun v => mul_nonneg (by norm_num) (positive (h.time_gt v)).le) ?_ i
  unfold allowance
  simpa only [mul_zero,Function.comp_apply] using
    (vanishes.comp a.diverges).const_mul (18:ℝ)

end
end Tidal.PhaseRate
