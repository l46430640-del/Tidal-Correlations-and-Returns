import Tidal.Crossover.Depth
import Tidal.Fluctuation.Matching
import Tidal.Subsequence.Limit
import Tidal.Sampling.Deviation

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! A single exceptional set at each length controls all short words,
including the two sequences after any admissible deletions. -/

open Trial
def tol (j : ℕ) := 1/((j:ℝ)+1)

theorem tol_pos (j : ℕ) : 0 < tol j := by unfold tol; positivity

structure Fair (j : ℕ) (u : Trial) : Prop where
  mismatch : |matched error u.p u.N u.s u.t| ≤ tol j*u.s.card
  words : ∀ r ≤ j, Uniform r (record r) (tol j) u
  erased : |Subsequence.share u.N u.p - Subsequence.price| ≤ tol j
  sampling : Sampling.Checked u.N u.p

theorem fair (j : ℕ) : ∀ᶠ u in reliable, Fair j u := by
  have ht (r : ℕ) : ∀ᶠ u in reliable, Uniform r (record r) (tol j) u := by
    have h := record_label r
    have hw : Tendsto (variation r (record r)) reliable (𝓝 0) := by
      rcases Nat.eq_zero_or_pos r with rfl|hr
      · exact h.variation_limit
      exact h.variation_of (Fluctuation.word_coordinate hr)
    filter_upwards [full r,hw.eventually_le_const (tol_pos j)] with u hu hv
    exact ⟨hu,hv,fun _ hf => (h.uniform_bound hu hf).trans hv⟩
  filter_upwards [Metric.tendsto_nhds.mp (deviation error_test) _ (tol_pos j),
    many.eventually (eventually_gt_atTop 0),
    Metric.tendsto_nhds.mp Subsequence.typical _ (tol_pos j),
    (eventually_all_finite (finite_Iic j)).mpr (fun r _ => ht r),Sampling.reliable_tests] with u hu hp he h hs
  rw [Real.dist_eq] at he
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (u.s.card:ℝ))] at hu
  exact ⟨((div_lt_iff₀ (by positivity)).mp hu).le,h,he.le,hs⟩

def rejected (j : ℕ) (η : ℝ) (n : ℕ) :=
  toMeasurable area {p | ∃ u : Trial, u.p = p ∧ u.N = n ∧ u.holes ≤ η*n ∧ ¬ Fair j u}

theorem fair_rate (j : ℕ) :
    ∃ η > 0, ∃ c > 0, ∀ᶠ n in atTop, area (rejected j η n) ≤ ENNReal.ofReal (exp (-c*n)) := by
  obtain ⟨η,hη,c,hc,ht⟩ := fair j
  refine ⟨η,hη,c,hc,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨E,he,hE⟩ := hn
  rw [rejected,measure_toMeasurable]
  refine le_trans (measure_mono ?_) he
  rintro p ⟨u,rfl,hu,hh,hf⟩
  exact by_contra fun hp => hf (hE u hu hh hp)

def entire (p : Pair) (n : ℕ) : Trial :=
  ⟨n,p,Finset.range n,Finset.range n,Finset.Subset.refl _,Finset.Subset.refl _,rfl⟩

theorem range_index (n i : ℕ) : indices n (Finset.range n) i = i := by
  rw [indices]
  split
  next h =>
    have he : (fun j : Fin (Finset.range n).card => j.val) =
        (Finset.range n).orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique _ (fun j => Finset.mem_range.mpr (by
        simpa using j.isLt)) (fun _ _ hi => hi)
    exact (congrFun he ⟨i,h⟩).symm
  next h => simp at h ⊢; omega

@[simp] theorem entire_holes (p : Pair) (n : ℕ) : (entire p n).holes = 0 := by
  simp [holes,entire]

theorem Fair.uncut {j n : ℕ} {p : Pair} (h : Fair j (entire p n)) :
    |diagSum error p n| ≤ tol j*n := by
  simpa only [entire,matched,Deviation.total,sample,range_index,Finset.card_range,diagSum] using h.mismatch

end
end Tidal.Crossover
