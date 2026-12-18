import Tidal.Spelling.Reading

open Set Filter Topology Real MeasureTheory
namespace Tidal.Alternation
noncomputable section
open BianchiIX Mixing Deviation Crossover
open Spelling (peak rate rate_pos)
open scoped Classical ENNReal

/-- Test for a run of k ones separated by single zeros. -/
def found (k n : ℕ) := {x | ∃ i < n, gaussMap^[i] x ∈ stroke k}

def missed (k : ℕ) : ℕ → Set ℝ
  | 0 => univ
  | n+1 => gaussMap^[2*k-1] ⁻¹' missed k n \ stroke k

theorem early (k n : ℕ) : γ.real (found k n) ≤ n*(2*peak k) := by
  induction n with
  | zero => simp [found]
  | succ n ih =>
    have h : found k (n+1) ⊆ found k n ∪ gaussMap^[n] ⁻¹' stroke k := by
      rintro x ⟨i,hi,hx⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl|h
      · exact Or.inr hx
      exact Or.inl ⟨i,h,hx⟩
    refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
    rw [(measurePreserving_gaussMap.iterate _).measureReal_preimage (stroke_meas _).nullMeasurableSet,
      stroke_eq,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (Spelling.comparison k).2

theorem passed {x : ℝ} {k n : ℕ} (h : x ∉ missed k n) :
    ∃ i, i+(2*k-1) ≤ n*(2*k-1) ∧ gaussMap^[i] x ∈ stroke k := by
  induction n generalizing x with
  | zero => exact (h (mem_univ _)).elim
  | succ n ih =>
    rw [Nat.succ_mul n]
    by_cases hi : x ∈ stroke k
    · exact ⟨0,by omega,hi⟩
    obtain ⟨i,hu,hv⟩ := ih (x := gaussMap^[2*k-1] x) (fun hm => h ⟨hm,hi⟩)
    exact ⟨i+(2*k-1),by omega,by rwa [Function.iterate_add_apply]⟩

theorem cost (k : ℕ) {A : Set ℝ} (ha : MeasurableSet A) :
    γ.real (gaussMap^[2*k-1] ⁻¹' A \ stroke k) ≤ exp (-(peak k/192))*γ.real A := by
  let E := gaussMap^[2*k-1] ⁻¹' A
  have he := measureReal_sdiff_add_inter (μ := γ) (s := E)
    (stroke_meas k) (measure_ne_top _ _)
  have ht : γ.real E = γ.real A :=
    (measurePreserving_gaussMap.iterate _).measureReal_preimage ha.nullMeasurableSet
  rw [ht,inter_comm] at he
  have hl := (Spelling.product Spelling.alternating (2*k-1) ha).1
  rw [← Spelling.exact_peak,← stroke_eq] at hl
  have hn := (Spelling.gauss (stroke k ∩ E)).1
  have hc := mul_le_mul_of_nonneg_left (Spelling.gauss A).2 (Spelling.peak_pos k).le
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(peak k/192)))
    (show 0 ≤ γ.real A from measureReal_nonneg)
  change γ.real (E \ stroke k) ≤ _
  change peak k * phase.real A/48 ≤ phase.real (stroke k ∩ E) at hl
  linarith only [he,hl,hn,hc,hp]

theorem late (k n : ℕ) :
    MeasurableSet (missed k n) ∧ γ.real (missed k n) ≤ exp (-(peak k/192)*n) := by
  induction n with
  | zero => simp [missed]
  | succ n ih =>
    refine ⟨((measurable_gaussMap.iterate _) ih.1).diff (stroke_meas k),?_⟩
    rw [Nat.cast_succ,mul_add,mul_one,exp_add,mul_comm (exp _)]
    exact (cost k ih.1).trans (mul_le_mul_of_nonneg_left ih.2 (exp_pos _).le)

end
end Tidal.Alternation
