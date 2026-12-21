import Tidal.Takeoff.Agree
import Mathlib.Data.Nat.Choose.Sum

open Set Filter Topology Metric
namespace Tidal.Weighted
noncomputable section
open scoped NNReal

open Takeoff
open scoped ContDiff ENat
variable {w x A B C : ℝ} {k l i : ℕ} {f g : ℝ → ℝ}

def jet (w : ℝ) (i : ℕ) (f : ℝ → ℝ) (x : ℝ) := w^i * iteratedDeriv i f x
def D (w : ℝ) (f : ℝ → ℝ) (x : ℝ) := w * deriv f x

@[simp] theorem zero (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : jet w 0 f x = f x := by
  simp [jet]

theorem step (w : ℝ) (i : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    jet w (i+1) f x = jet w i (D w f) x := by
  unfold D
  simp only [jet,iteratedDeriv_const_mul_field,iteratedDeriv_succ',pow_succ,mul_assoc]

theorem jet_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (w : ℝ) (i : ℕ) :
    jet w i (f+g) x = jet w i f x + jet w i g x := by
  simp only [jet,iteratedDeriv_add (grade hf i) (grade hg i),mul_add]

theorem jet_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (w : ℝ) (i : ℕ) :
    jet w i (f-g) x = jet w i f x - jet w i g x := by
  simp only [jet,iteratedDeriv_sub (grade hf i) (grade hg i),mul_sub]

theorem jet_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (w : ℝ) (i : ℕ) :
    jet w i (f*g) x = ∑ j ∈ Finset.range (i+1),
      (i.choose j:ℝ) * jet w j f x * jet w (i-j) g x := by
  unfold jet
  rw [iteratedDeriv_mul (grade hf i) (grade hg i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : w^i = w^j * w^(i-j) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [he]
  ring

structure Control (w : ℝ) (k : ℕ) (x : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bounds : ∀ i ≤ k, |jet w i f x| ≤ A

namespace Control
variable (h : Control w k x f A)
include h

theorem value : |f x| ≤ A := by simpa using h.bounds 0 (Nat.zero_le _)

theorem nonneg : 0 ≤ A := (abs_nonneg _).trans h.value

theorem cong (e : g =ᶠ[𝓝 x] f) : Control w k x g A := by
  refine ⟨h.smooth.congr_of_eventuallyEq e,fun i hi => ?_⟩
  rw [jet,e.iteratedDeriv_eq i]; exact h.bounds _ hi

theorem mono (he : A ≤ B) : Control w k x f B :=
  ⟨h.smooth,fun _ hi => (h.bounds _ hi).trans he⟩

theorem lower (he : l ≤ k) : Control w l x f A :=
  ⟨h.smooth,fun _ hi => h.bounds _ (hi.trans he)⟩

theorem scale (c : ℝ) : Control w k x (fun y => c*f y) (|c| * A) := by
  refine ⟨contDiffAt_const.mul h.smooth,fun i hi => ?_⟩
  rw [jet,iteratedDeriv_const_mul_field,mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bounds _ hi) (abs_nonneg _)

theorem add (hg : Control w k x g B) : Control w k x (f+g) (A+B) :=
  ⟨h.smooth.add hg.smooth,fun i hi => by
    rw [jet_add h.smooth hg.smooth]
    exact (abs_add_le ..).trans (add_le_add (h.bounds _ hi) (hg.bounds _ hi))⟩

theorem sub (hg : Control w k x g B) : Control w k x (f-g) (A+B) :=
  ⟨h.smooth.sub hg.smooth,fun i hi => by
    rw [jet_sub h.smooth hg.smooth]
    exact (abs_sub ..).trans (add_le_add (h.bounds _ hi) (hg.bounds _ hi))⟩

omit h in
theorem const (c : ℝ) : Control w k x (fun _ => c) |c| := by
  refine ⟨contDiffAt_const,fun i _ => ?_⟩
  rcases i with _|i <;> simp [jet,iteratedDeriv_const]

omit h in
theorem down (hf : Control w (k+1) x f A) : Control w k x (D w f) A := by
  refine ⟨contDiffAt_const.mul (hf.smooth.derivWithin (by simp)),fun i hi => ?_⟩
  rw [← step]; exact hf.bounds _ (Nat.succ_le_succ hi)

omit h in
theorem up (hf : ContDiffAt ℝ ∞ f x) (hv : |f x| ≤ A) (hd : Control w k x (D w f) A) :
    Control w (k+1) x f A := by
  refine ⟨hf,?_⟩
  rintro (_|i) hi
  · rwa [zero]
  · rw [step]; exact hd.bounds _ (Nat.le_of_succ_le_succ hi)

end Control

theorem choose_sum (n : ℕ) : ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) = 2^n := by
  exact_mod_cast Nat.sum_range_choose n

theorem sum_control {u : ℕ → ℝ} (hk : i ≤ k)
    (hA : 0 ≤ A) (hu : ∀ j ≤ i, |u j| ≤ (i.choose j:ℝ)*A) :
    |∑ j ∈ Finset.range (i+1), u j| ≤ 2^k * A := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun j hj => hu j (Nat.le_of_lt_succ
    (Finset.mem_range.mp hj)))).trans ?_
  rw [← Finset.sum_mul,choose_sum]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hA

theorem Control.mul (h : Control w k x f A) (hg : Control w k x g B) :
    Control w k x (f*g) (2^k * (A*B)) := by
  refine ⟨h.smooth.mul hg.smooth,fun i hi => ?_⟩
  rw [jet_mul h.smooth hg.smooth]
  apply sum_control hi (mul_nonneg h.nonneg hg.nonneg)
  intro j hj
  simp only [abs_mul,Nat.abs_cast,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (h.bounds _ (hj.trans hi)) (hg.bounds _ ((Nat.sub_le i j).trans hi))
      (abs_nonneg _) h.nonneg) (by positivity)

end
end Tidal.Weighted
