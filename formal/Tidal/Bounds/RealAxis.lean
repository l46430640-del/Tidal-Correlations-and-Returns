import Tidal.Bounds.Final

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

open Jets
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {f : α → ℂ × P → ℂ}

theorem real_cast (s : Scale α) :
    Over (s.space ℂ) (s.space ℝ) (fun z => (z.1,(z.2:ℂ))) :=
  Scale.comp (f := fun _ (x : ℝ) => (x:ℂ)) (.of_forall fun _ => (Complex.norm_real _).le)

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
theorem real_axis (hp : Tiny s a p) (ha : Late s a) :
    Over (s.space (ℂ × P)) (s.space ℝ) (fun z => (z.1,(z.2:ℂ),p z.1)) :=
  ⟨(slice hp ha).tends.comp (real_cast s).tends,fun _ => rfl⟩

theorem Tame.real_order (hf : Tame s f) (hp : Tiny s a p) (ha : Late s a) (n : ℕ) :
    Bounded (s.space ℝ) (fun z => iteratedDeriv n (onLine (f z.1) (p z.1)) z.2) := by
  have ht := real_axis hp ha
  obtain ⟨k,hk⟩ := (hf.iterate (axis P) n).size.pull ht
  refine ⟨k,?_⟩
  filter_upwards [ht.tends.eventually hf.localFn,hk] with z hz h
  rw [line_at hz,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans h

theorem real_bound {ι : Type*} [Finite ι] {g : ι → α → ℝ → ℝ}
    (hg : ∀ j, Bounded (s.space ℝ) (fun z => g j z.1 z.2)) :
    ∃ k, ∀ᶠ z in (s.space ℝ).l, ∀ j, |g j z.1 z.2| ≤ s.size k z.1 := by
  choose k hk using hg
  obtain ⟨b,hb⟩ := (finite_range k).exists_le
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hk,(s.space ℝ).nonneg] with z hz h j
  rw [← Real.norm_eq_abs]
  exact (hz j).trans (Scale.mono h (hb (k j) (mem_range_self _)))

theorem Scale.closed {Q : α × ℝ → Prop} (h : ∀ᶠ z in (s.space ℝ).l, Q z) :
    ∃ k, 0 < k ∧ ∀ᶠ i in s.l, ∀ x, |x| ≤ s.size (-k) i → Q (i,x) := by
  obtain ⟨k,hk⟩ := Scale.uniform.mp h
  refine ⟨|k|+1,by positivity,?_⟩
  filter_upwards [hk,s.top.eventually (eventually_gt_atTop 0)] with i hi ht x hx
  apply hi
  rw [Real.norm_eq_abs]
  exact hx.trans_lt (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (by linarith [neg_le_abs k]) ht))

end
end Tidal.Bounds
