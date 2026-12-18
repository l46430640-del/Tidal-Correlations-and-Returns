import Tidal.Stability.Diagonal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Spatial jets of a smooth substitution. Its highest derivative
enters linearly, with coefficients bounded on compact sets of lower jets. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : E → F} {x : ℝ}

abbrev Jet (E : Type) (k : ℕ) := Fin (k+1) → E

def list (k : ℕ) (f : ℝ → E) (x : ℝ) : Jet E k := fun i => iteratedDeriv i.val f x

def lift (g : E → F) : ∀ k, Jet E k → F
  | 0 => fun p => g (p 0)
  | k+1 => fun p => fderiv ℝ (lift g k) (fun i => p i.castSucc) (fun i => p i.succ)

theorem lift_smooth (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (lift g k) := by
  induction k with
  | zero => rw [lift]; exact hg.comp (contDiff_apply ℝ E 0)
  | succ k ih =>
    rw [lift]
    exact ((ih.fderiv_right (by simp)).comp (by fun_prop)).clm_apply (by fun_prop)

theorem next (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (by exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x).hasDerivAt

theorem lift_eq (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (g ∘ f) x = lift g k (list k f x) := by
  induction k generalizing x with
  | zero => simp [lift,list]
  | succ k ih =>
    have hd : HasDerivAt (list k f) (fun i => list (k+1) f x i.succ) x :=
      hasDerivAt_pi.mpr fun i => next hf _ x
    rw [iteratedDeriv_succ,funext ih,lift]
    exact (((lift_smooth hg k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hd).deriv

variable [FiniteDimensional ℝ E] {B M : ℝ}

omit [NormedSpace ℝ F] in
theorem ball_bound (hg : Continuous g) (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, ‖x‖ ≤ B → ‖g x‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) B).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max 1 K,le_max_left _ _,fun x hx =>
    (hK x (by simpa [Metric.mem_closedBall])).trans (le_max_right _ _)⟩

def CBound (k : ℕ) (f : ℝ → E) (B : ℝ) :=
  ∀ j ≤ k, ∀ x, ‖iteratedDeriv j f x‖ ≤ B

theorem outer (hg : ContDiff ℝ ∞ g) (k : ℕ) (hB : 1 ≤ B) :
    ∃ K, 1 ≤ K ∧ ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → CBound k f B →
      ∀ x, ‖iteratedDeriv k (g ∘ f) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := ball_bound (lift_smooth hg k).continuous B
  refine ⟨K,hK,fun hf hb x => ?_⟩
  rw [lift_eq hg hf]
  exact h _ ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B)).mpr fun i => hb _ (Nat.le_of_lt_succ i.isLt) x)

theorem linear (hg : ContDiff ℝ ∞ g) (k : ℕ) (hB : 1 ≤ B) :
    ∃ K, 1 ≤ K ∧ ∀ {f : ℝ → E} {M : ℝ}, ContDiff ℝ ∞ f → CBound k f B → B ≤ M →
      (∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ M) →
      ∀ x, ‖iteratedDeriv (k+1) (g ∘ f) x‖ ≤ K*M := by
  obtain ⟨K,hK,h⟩ := ball_bound ((lift_smooth hg k).fderiv_right
    (m := ∞) (by simp)).continuous B
  refine ⟨K,hK,fun {_ M} hf hb hm hd x => ?_⟩
  rw [lift_eq hg hf,lift]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  apply mul_le_mul _ _ (norm_nonneg _) (by linarith)
  · apply h
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B)).mpr
    exact fun i => hb _ (Nat.le_of_lt_succ i.isLt) x
  · apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ M)).mpr
    intro i
    change ‖iteratedDeriv (i.val+1) _ x‖ ≤ M
    by_cases hi : i.val = k
    · rw [hi]
      exact hd x
    exact (hb _ (by omega) _).trans hm

end
end Tidal.March
