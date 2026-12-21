import Tidal.Smooth.Algebra

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Disk Jets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {a : ℝ} {n : ℕ}
  {U : Set X} {f g : ℝ → X → ℂ}
open scoped ContDiff

def Series (a : ℝ) (U : Set X) (f : ℝ → X → ℂ) := ∀ n, Level a U n f

omit [NormedSpace ℂ X] in
theorem primitive_rate (hf : ContinuousOn (Function.uncurry f) (Ici a ×ˢ U)) :
    Rate a U (Disk.primitive (Segment.ray a) f) f := by
  intro t ht x hx
  exact (Segment.ray a).deriv (hf.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ h => ⟨h,hx⟩)) ht

theorem Series.primitive [FiniteDimensional ℂ X] (hf : Series a U f) (ho : IsOpen U) :
    Series a U (Disk.primitive (Segment.ray a) f) := by
  have h := (hf 0).base
  have hi : Slice a U (Disk.primitive (Segment.ray a) f) :=
    ⟨primitive_joint _ h.cont,fun _ ht _ hx =>
      holo_integral isClosed_Ici ho ht Icc_subset_Ici_self h.cont h.diff hx⟩
  intro n
  cases n with
  | zero => rw [Level]; exact hi
  | succ n => exact Level.create hi (primitive_rate h.cont) (hf n)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {V : Set (ℂ × P)} {p : P} {J : Set ℝ} {u : ℝ → ℂ × P → ℂ}

def along (u : ℝ → ℂ × P → ℂ) (p : P) (t x : ℝ) := (u t (x,p)).re

omit [FiniteDimensional ℂ P] in
theorem Slice.along (hu : Slice a V u) (hj : ∀ x ∈ J, ((x:ℂ),p) ∈ V) :
    ContinuousOn (Function.uncurry (Smooth.along u p)) (Ici a ×ˢ J) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1,(z.2:ℂ),p)) := by fun_prop
  exact Complex.continuous_re.comp_continuousOn
    (hu.cont.comp hc.continuousOn (fun _ hz => ⟨hz.1,hj _ hz.2⟩))

theorem Level.along (hu : Level a V n u) (ho : IsOpen V) (hJ : IsOpen J)
    (hj : ∀ x ∈ J, ((x:ℂ),p) ∈ V) :
    ContDiffOn ℝ n (Function.uncurry (Smooth.along u p)) (Ici a ×ˢ J) := by
  induction n generalizing u with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact hu.base.along hj
  | succ n ih =>
    obtain ⟨v,ht,hv⟩ := hu.step
    exact regular hJ (fun t h x hx => LocalWave.real_velocity (ht t h _ (hj x hx)))
      (fun t h x hx => line_deriv (hu.base.diff t h _ (hj x hx))) (ih hv)
      (ih (hu.lower.spatial ho (axis P)))

theorem Series.smooth (hu : Series a V u) (ho : IsOpen V) (hJ : IsOpen J)
    (hj : ∀ x ∈ J, ((x:ℂ),p) ∈ V) :
    ContDiffOn ℝ ∞ (Function.uncurry (along u p)) (Ici a ×ˢ J) := by
  rw [contDiffOn_infty]
  exact fun n => (hu n).along ho hJ hj

end
end Tidal.Smooth
