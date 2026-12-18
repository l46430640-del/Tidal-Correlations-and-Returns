import BianchiIX.Literature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The real pointwise ergodic theorem for an ergodic probability space.
The observable need only be integrable. No invertibility is assumed. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Tidal
noncomputable section

variable {X : Type*} {T : X → X} {g : X → ℝ}

-- Maximum of the first n partial sums, including the empty sum.
private def peak (T : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (g x + peak T g n (T x))

private theorem peak_nonneg (T : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ peak T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private theorem peak_mono (T : X → X) (g : X → ℝ) (x : X) :
    Monotone (fun n => peak T g n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nonneg T g 1 x
  | succ n ih => exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

private theorem peak_integrable [MeasurableSpace X] {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (peak T g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero X ℝ μ).sup (hg.add (hT.integrable_comp_of_integrable ih))

private theorem sum_le_peak (T : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T g n x ≤ peak T g n x := by
  induction n generalizing x with
  | zero => rw [birkhoffSum_zero]; exact le_rfl
  | succ n ih =>
    rw [birkhoffSum_succ', peak]
    exact le_max_of_le_right (add_le_add_right (ih (T x)) _)

private theorem peak_diff (T : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    peak T g n x - peak T g n (T x) ≤ {z | 0 < peak T g n z}.indicator g x := by
  by_cases hx : 0 < peak T g n x
  · rw [Set.indicator_of_mem (show x ∈ {z | 0 < peak T g n z} from hx)]
    have H := peak_mono T g x (Nat.le_succ n)
    change peak T g n x ≤ max 0 (g x + peak T g n (T x)) at H
    exact sub_le_iff_le_add.mpr ((le_max_iff.mp H).resolve_left (not_le.mpr hx))
  · rw [Set.indicator_of_notMem (show x ∉ {z | 0 < peak T g n z} from hx)]
    exact sub_nonpos.mpr ((not_lt.mp hx).trans (peak_nonneg T g n _))

private theorem peak_bounded_iff (T : X → X) (g : X → ℝ) (x : X) :
    (∃ k : ℕ, ∀ n, peak T g n (T x) ≤ k) ↔ ∃ k : ℕ, ∀ n, peak T g n x ≤ k := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := exists_nat_gt (g x + k)
    refine ⟨l, fun n => ?_⟩
    cases n with
    | zero => exact Nat.cast_nonneg _
    | succ n => exact max_le (Nat.cast_nonneg _) ((add_le_add_right (hk n) _).trans hl.le)
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := exists_nat_gt ((k : ℝ) - g x)
    refine ⟨l, fun n => ?_⟩
    have h : g x + peak T g n (T x) ≤ (k : ℝ) := (le_max_right _ _).trans (hk (n + 1))
    linarith

/-- A negative mean forces an a.e. upper bound on all partial sums. -/
theorem ae_bounded_sum [MeasurableSpace X] {μ : Measure X}
    (hT : Ergodic T μ) (hg : Integrable g μ)
    (hneg : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n, birkhoffSum T g n x ≤ k := by
  let E := {x | ∃ k : ℕ, ∀ n, peak T g n x ≤ k}
  have hi := peak_integrable hT.toMeasurePreserving hg
  have hm : NullMeasurableSet E μ := by
    change NullMeasurableSet {x | ∃ k : ℕ, ∀ n, peak T g n x ≤ k} μ
    simp_rw [ofPred_exists, ofPred_forall]
    exact .iUnion fun k => .iInter fun n => nullMeasurableSet_le (hi n).aemeasurable aemeasurable_const
  have he : T ⁻¹' E = E := Set.ext (peak_bounded_iff T g)
  rcases hT.quasiErgodic.ae_mem_or_ae_notMem₀ hm (Filter.EventuallyEq.of_eq he) with h | h
  · filter_upwards [h] with x hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, fun n => (sum_le_peak T g n x).trans (hk n)⟩
  let F (n : ℕ) := {z | 0 < peak T g n z}.indicator g
  have hF (n : ℕ) : Integrable (F n) μ :=
    hg.indicator₀ (nullMeasurableSet_lt aemeasurable_const (hi n).aemeasurable)
  have hpos (n : ℕ) : 0 ≤ ∫ x, F n x ∂μ := by
    have hp := hT.toMeasurePreserving
    have hc : Integrable (fun x => peak T g n (T x)) μ := hp.integrable_comp_of_integrable (hi n)
    have heq : (∫ x, peak T g n (T x) ∂μ) = ∫ x, peak T g n x ∂μ := by
      rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact (hi n).aestronglyMeasurable),
        hp.map_eq]
    calc
      0 = ∫ x, peak T g n x - peak T g n (T x) ∂μ := by rw [integral_sub (hi n) hc, heq, sub_self]
      _ ≤ _ := integral_mono ((hi n).sub hc) (hF n) (peak_diff T g n)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => (hF n).aestronglyMeasurable) hg.norm
    · intro n
      apply ae_of_all
      intro x
      by_cases hx : 0 < peak T g n x <;> simp [F, hx]
    filter_upwards [h] with x hx
    obtain ⟨n, hn⟩ : ∃ n, 0 < peak T g n x := by
      by_contra! hle
      exact hx ⟨0, by simpa using hle⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm'
    exact (Set.indicator_of_mem (show x ∈ {z | 0 < peak T g m z} from
      hn.trans_le (peak_mono T g x hm')) g).symm
  exact (hneg.not_ge (ge_of_tendsto hlim (Eventually.of_forall hpos))).elim

theorem pointwise (X : Type*) [MeasurableSpace X] : BianchiIX.Literature.BirkhoffErgodicInput X := by
  intro μ hprob T hT f hf
  let a := ∫ x, f x ∂μ
  have hconst (c : ℝ) (n : ℕ) (x : X) :
      birkhoffSum T (fun _ => c) n x = (n : ℝ) * c := by simp [birkhoffSum]
  have h (i : ℕ) : ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n : ℕ,
      |birkhoffSum T f n x - (n : ℝ) * a| ≤ k + (n : ℝ) * (1 / ((i : ℝ) + 1)) := by
    let e := 1 / ((i : ℝ) + 1)
    have he : 0 < e := by unfold e; positivity
    have hh : (∫ x, f x - (a + e) ∂μ) < 0 := by
      rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]
      change a - (a + e) < 0
      linarith
    have hl : (∫ x, (a - e) - f x ∂μ) < 0 := by
      rw [integral_sub (integrable_const _) hf, integral_const, probReal_univ, one_smul]
      change a - e - a < 0
      linarith
    filter_upwards [ae_bounded_sum hT (hf.sub (integrable_const (a + e))) hh,
      ae_bounded_sum hT ((integrable_const (a - e)).sub hf) hl] with x hu hd
    obtain ⟨u, hu⟩ := hu
    obtain ⟨d, hd⟩ := hd
    refine ⟨max u d, fun n => ?_⟩
    specialize hu n
    specialize hd n
    rw [birkhoffSum_sub, hconst] at hu hd
    rw [Nat.cast_max, abs_le]
    constructor <;> linarith [le_max_left (u : ℝ) d, le_max_right (u : ℝ) d]
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨i, hi⟩ := exists_nat_gt (2 / δ)
  have hi' : 1 / ((i : ℝ) + 1) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).mp hi]
  obtain ⟨k, hk⟩ := hx i
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).eventually
    (gt_mem_nhds (half_pos hδ)), eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  change (k : ℝ) / n < δ / 2 at hn
  change dist ((n : ℝ)⁻¹ • birkhoffSum T f n x) a < δ
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, div_sub' hp.ne', abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  rw [div_lt_iff₀ hp] at hn
  linarith [hk n, mul_lt_mul_of_pos_left hi' hp]

end
end Tidal
