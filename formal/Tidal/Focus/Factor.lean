import Tidal.Focus.Estimates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

def weight (x : V) : V := ⟨fun i => exp (x i),x.continuous.rexp⟩
@[simp] theorem weight_apply (x : V) (i : I) : weight x i = exp (x i) := rfl

theorem Rate.weighted (h : Rate x y) : Rate (weight x) (weight x * y) :=
  fun t ht => (h t ht).exp

theorem Rate.neg (h : Rate x y) : Rate (-x) (-y) :=
  fun t ht => (h t ht).neg

theorem unique (hp : Rate p (x*p+y)) (hq : Rate q (x*q+y)) (he : p 0 = q 0) :
    p = q := by
  have hh : Rate (weight (-integral x)*(p-q)) 0 := by
    apply ((primitive x).neg.weighted.mul (hp.sub hq)).eq
    intro t
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.neg_apply,
      ContinuousMap.mul_apply,ContinuousMap.zero_apply]
    ring
  ext t
  have h := origin hh t
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,he,sub_self,mul_zero,weight_apply] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (exp_pos _).ne')

theorem Bound.integrated (hx : Bound x a) (ha : 0 ≤ a) : Bound (integral x) a :=
  fun i => (sweep_bound x i).trans ((ContinuousMap.norm_le _ ha).mpr hx)

theorem Bound.factor (hx : Bound x a) : Bound (weight x) (exp a) := by
  intro i
  rw [weight_apply,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (le_trans (le_abs_self _) (hx i))

theorem Bound.prod (hx : Bound x a) (hy : Bound y b) : Bound (x*y) (a*b) := by
  intro i
  rw [ContinuousMap.mul_apply,abs_mul]
  exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

theorem Bound.sum (hx : Bound x a) (hy : Bound y b) : Bound (x+y) (a+b) :=
  fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

theorem Bound.neg (hx : Bound x a) : Bound (-x) a :=
  fun i => by rw [ContinuousMap.neg_apply,abs_neg]; exact hx i

theorem linear (hk : 0 ≤ k) (hx : Bound x k) (hy : Bound y k) :
    ∃ p : V, p 1 = 0 ∧ Rate p (x*p+y) ∧ Bound p (exp k*(exp k*k+exp k*k)) := by
  let z := weight (-integral x)*y
  let f := integral z - fixed (total z)
  refine ⟨weight (integral x)*f,?_,?_,?_⟩
  · simp [f,total]
  · have hf : Rate f z := by simpa [f] using (primitive z).sub (constant (total z))
    apply ((primitive x).weighted.mul hf).eq
    intro i
    simp only [z,ContinuousMap.mul_apply,ContinuousMap.add_apply,weight_apply,ContinuousMap.neg_apply]
    rw [← mul_assoc (exp _) (exp _) _,← exp_add,add_neg_cancel,exp_zero]
    ring
  have hb := hx.integrated hk
  have hu : Bound (integral z) (exp k*k) :=
    (hb.neg.factor.prod hy).integrated (by positivity)
  exact hb.factor.prod (fun i => (abs_sub _ _).trans (add_le_add (hu i) (hu 1)))

end
end Tidal.Focus
