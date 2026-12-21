import Tidal.Bounds.Derivative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {u v : α → ℂ × P → ℂ}

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
theorem line_over (s : Scale α) (P : Type*) [NormedAddCommGroup P] :
    Over (s.space (ℂ × P)) (s.space P) (fun z => (z.1,0,z.2)) :=
  Scale.comp (f := fun _ y => (0,y)) (.of_forall fun _ => by simp [Prod.norm_def])

omit [FiniteDimensional ℂ P] in
theorem Tame.trace (hu : Tame s u) : Tame s (fun i p => u i (0,p)) :=
  hu.comp (u := fun _ y => (0,y))
    (.of_forall fun _ => (differentiableAt_const _).prodMk differentiableAt_id)
    (.of_forall fun _ => by simp [Prod.norm_def])

omit [FiniteDimensional ℂ P] in
theorem Tame.reset (hu : Tame s u) : Tame s (fun i (x : ℂ × P) => u i (0,x.2)) :=
  hu.comp (u := fun _ (z : ℂ × P) => (0,z.2))
    (.of_forall fun _ => (differentiableAt_const _).prodMk differentiableAt_snd)
    (.of_forall fun _ => by simp [Prod.norm_def])

theorem Tame.primitive (hu : Tame s u) : Tame s (fun i => Jets.primitive (u i)) := by
  obtain ⟨a,b,h⟩ := uniform.mp hu
  apply uniform.mpr
  refine ⟨min 0 a,b,?_⟩
  filter_upwards [h,s.nonneg] with i hi hg x hx
  have hx' : x ∈ ball ((0:ℂ),(0:P)) (s.size a i) :=
    mem_ball_zero_iff.mpr (hx.trans_le (Scale.mono hg (min_le_right _ _)))
  have hx0 := hx.trans_le (Scale.mono hg (min_le_left _ _))
  rw [Scale.zero] at hx0
  refine ⟨(differentiate_primitive (fun y hy => (hi y (mem_ball_zero_iff.mp hy)).1) hx').1, ?_⟩
  unfold Jets.primitive
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := s.size b i) ?_).trans_eq
    (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hm := hi _ (mem_ball_zero_iff.mp (within (Ioc_subset_Icc_self ht) hx'))
  rw [density,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((norm_fst_le x).trans hx0.le)).trans hm.2

theorem Tame.extend (hu : Tame s u) (hv : Tame s v) :
    Tame s (fun i => Jets.extend (u i) (v i)) :=
  hu.reset.add hv.primitive

end
end Tidal.Bounds
