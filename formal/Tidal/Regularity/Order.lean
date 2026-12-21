import Tidal.Stability.Both
import Tidal.Stability.Jet

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f g u : Point → Vec ι} {n k : ℕ}
  {A B t P e b C x : ℝ}

def trace (f : Point → Vec ι) (t : ℝ) (i : ι) := fun x => f (t,x) i

def Close (k : ℕ) (t e : ℝ) (f g : Point → Vec ι) :=
  ∀ x i, ∀ j ≤ k, |iteratedDeriv j (trace f t i-trace g t i) x| ≤ e

omit [Fintype ι] in
theorem Close.relax (h : Close k t e f g) (he : e ≤ b) : Close k t b f g :=
  fun x i j hj => (h x i j hj).trans he

omit [Fintype ι] in
theorem Close.lower (h : Close k t e f g) (hn : n ≤ k) : Close n t e f g :=
  fun x i j hj => h x i j (hj.trans hn)

omit [Fintype ι] in
theorem Close.value (h : Close k t e f g) (x : ℝ) (i : ι) :
    |f (t,x) i-g (t,x) i| ≤ e := by
  simpa [trace] using h x i 0 (Nat.zero_le _)

theorem Close.norm (h : Close k t e f g) (he : 0 ≤ e) (x : ℝ) :
    ‖f (t,x)-g (t,x)‖ ≤ e :=
  (pi_norm_le_iff_of_nonneg he).mpr fun i => h.value x i

theorem space (hf : Sol E P f) (t : ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (trace f t i) (X f (t,x) i) x :=
  Weaver.angular ((contDiff_pi.mp hf.smooth i).differentiable (by simp) _)

abbrev lift (f : Point → Vec ι) := jet (0,1) f

theorem lift_iff (hf : Sol E P f) (hg : Sol E P g) :
    Close k t e (lift f) (lift g) ↔ Close (k+1) t e f g := by
  have hs (i : ι) : deriv (trace f t i - trace g t i) =
      trace (X f) t i-trace (X g) t i :=
    funext fun x => ((space hf t i x).sub (space hg t i x)).deriv
  constructor
  · intro h x i j hj
    cases j with
    | zero => exact h x (0,i) 0 (Nat.zero_le _)
    | succ j =>
      rw [iteratedDeriv_succ',hs]
      exact h x (1,i) j (Nat.le_of_succ_le_succ hj)
  rintro h x ⟨l,i⟩ j hj
  have h₀ := h x i j (hj.trans k.le_succ)
  have h₁ := h x i (j+1) (Nat.succ_le_succ hj)
  rw [iteratedDeriv_succ',hs] at h₁
  fin_cases l
  · exact h₀
  · exact h₁
  exact h₁

theorem continuous (hp : 0 < P) (hf : Sol E P f) (k : ℕ) (A B : ℝ) :
    ∃ C > (0:ℝ), ∀ g, Sol E P g → ∀ e ≥ (0:ℝ), C*e < 1 → Close k A e g f →
      ∀ t, |t-A| ≤ B → Close k t (C*e) g f := by
  induction k generalizing ι with
  | zero =>
    obtain ⟨D,hD,hh⟩ := slab_estimate hp hf A B
    refine ⟨D,hD,fun g hg e he hd h t ht x i j hj => ?_⟩
    have hu := hh g hg e he (fun y _ => h.norm he y) t ht x
    have hv := (min_le_iff.mp hu).resolve_right hd.not_ge
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [iteratedDeriv_zero]
    exact (norm_le_pi_norm (g (t,x)-f (t,x)) i).trans hv
  | succ k ih =>
    obtain ⟨D,hD,hh⟩ := ih (prolong hf (0,1))
    refine ⟨D,hD,fun g hg e he hd h t ht => (lift_iff hg hf).mp ?_⟩
    exact hh _ (prolong hg (0,1)) e he hd ((lift_iff hg hf).mpr h) t ht

end
end Tidal.Regularity
