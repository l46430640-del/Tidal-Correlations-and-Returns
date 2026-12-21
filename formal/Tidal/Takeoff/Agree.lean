import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Filter Topology Metric
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open scoped ContDiff
variable {f g u v : ℝ → ℝ} {m n : ℕ} {x : ℝ}

theorem grade {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) : ContDiffAt ℝ k f x :=
  hf.of_le (by exact WithTop.coe_le_coe.mpr le_top)

structure Agree (x : ℝ) (n : ℕ) (f g : ℝ → ℝ) : Prop where
  left : ContDiffAt ℝ ∞ f x
  right : ContDiffAt ℝ ∞ g x
  equal : ∀ k < n, iteratedDeriv k f x = iteratedDeriv k g x

namespace Agree

theorem refl (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) : Agree x n f f :=
  ⟨hf,hf,fun _ _ => rfl⟩

theorem symm (h : Agree x n f g) : Agree x n g f :=
  ⟨h.right,h.left,fun _ hk => (h.equal _ hk).symm⟩

theorem congr (h : Agree x n f g) (hf : u =ᶠ[𝓝 x] f) (hg : v =ᶠ[𝓝 x] g) :
    Agree x n u v :=
  ⟨h.left.congr_of_eventuallyEq hf,h.right.congr_of_eventuallyEq hg,
    fun k hk => (hf.iteratedDeriv_eq k).trans ((h.equal k hk).trans (hg.iteratedDeriv_eq k).symm)⟩

theorem value (h : Agree x n f g) (hn : 0 < n) : f x = g x := by
  simpa only [iteratedDeriv_zero] using h.equal _ hn

theorem mono (h : Agree x n f g) (hm : m ≤ n) : Agree x m f g :=
  ⟨h.left,h.right,fun _ hk => h.equal _ (hk.trans_le hm)⟩

theorem lower (h : Agree x (n+1) f g) : Agree x n (deriv f) (deriv g) := by
  refine ⟨h.left.derivWithin (by simp),h.right.derivWithin (by simp),?_⟩
  intro k hk
  rw [← iteratedDeriv_succ',← iteratedDeriv_succ']
  exact h.equal _ (by omega)

theorem lift (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : f x = g x) (he : Agree x n (deriv f) (deriv g)) : Agree x (n+1) f g := by
  refine ⟨hf,hg,?_⟩
  rintro (_|k) hk
  · simpa only [iteratedDeriv_zero]
  · rw [iteratedDeriv_succ',iteratedDeriv_succ']
    exact he.equal _ (by omega)

theorem add (h : Agree x n f g) (l : Agree x n u v) : Agree x n (f+u) (g+v) := by
  refine ⟨h.left.add l.left,h.right.add l.right,?_⟩
  intro k hk
  rw [iteratedDeriv_add (grade h.left _) (grade l.left _),
    iteratedDeriv_add (grade h.right _) (grade l.right _),h.equal k hk,l.equal k hk]

theorem sub (h : Agree x n f g) (l : Agree x n u v) : Agree x n (f-u) (g-v) := by
  refine ⟨h.left.sub l.left,h.right.sub l.right,?_⟩
  intro k hk
  rw [iteratedDeriv_sub (grade h.left _) (grade l.left _),
    iteratedDeriv_sub (grade h.right _) (grade l.right _),h.equal k hk,l.equal k hk]

theorem mul (h : Agree x n f g) (l : Agree x n u v) : Agree x n (f*u) (g*v) := by
  refine ⟨h.left.mul l.left,h.right.mul l.right,?_⟩
  intro k hk
  rw [iteratedDeriv_mul (grade h.left _) (grade l.left _),
    iteratedDeriv_mul (grade h.right _) (grade l.right _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [h.equal j (by omega),l.equal (k-j) (by omega)]

theorem inv (h : Agree x n f g) (hf : f x ≠ 0) (hg : g x ≠ 0) : Agree x n f⁻¹ g⁻¹ := by
  have ha := (h.left.inv hf).mul (h.right.inv hg)
  apply (h.symm.mul (refl ha n)).congr
  · filter_upwards [h.right.continuousAt.eventually_ne hg] with y hy
    simp only [Pi.mul_apply,Pi.inv_apply]
    field_simp
  · filter_upwards [h.left.continuousAt.eventually_ne hf] with y hy
    simp only [Pi.mul_apply,Pi.inv_apply]
    field_simp

theorem div (h : Agree x n f g) (l : Agree x n u v) (hu : u x ≠ 0) (hn : 0 < n) :
    Agree x n (f/u) (g/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (l.inv hu (by rwa [← l.value hn]))

end Agree

end
end Tidal.Takeoff
