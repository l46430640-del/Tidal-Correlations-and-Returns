import Tidal.Strip.Datum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
open Jets
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {u v : α → ℂ × P → ℂ}
  {R : Submodule ℝ P}

def scalar : Submodule ℝ ℂ where
  carrier := {z | z.im = 0}
  zero_mem' := rfl
  add_mem' := by
    intro z y hz hy
    change z.im = 0 at hz
    change y.im = 0 at hy
    exact (congrArg₂ (· + ·) hz hy).trans (add_zero _)
  smul_mem' := by
    intro a z hz
    change z.im = 0 at hz
    change (a • z).im = 0
    simp [hz]

abbrev plane (R : Submodule ℝ P) : Submodule ℝ (ℂ × P) := scalar.prod R

omit [FiniteDimensional ℂ P] in
theorem axis_real (R : Submodule ℝ P) : axis P ∈ plane R :=
  ⟨show (1:ℂ).im = 0 from rfl,R.zero_mem⟩

theorem axis_norm (P : Type*) [NormedAddCommGroup P] : ‖axis P‖ ≤ 1 := by
  simp [axis,Prod.norm_def]

omit [FiniteDimensional ℂ P] in
theorem real_integral {f : ℂ × P → ℂ} {x : ℂ × P} {r : ℝ}
    (hf : ∀ y ∈ ball (0,0) r, y ∈ plane R → (f y).im = 0)
    (hx : x ∈ ball (0,0) r) (hr : x ∈ plane R) :
    (primitive f x).im = 0 := by
  unfold primitive
  by_cases h : IntervalIntegrable (fun t => density f t x) volume 0 1
  · change Complex.imCLM (∫ t in (0:ℝ)..1, density f t x) = 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm h]
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume))
    apply intervalIntegral.integral_congr
    intro t ht
    have hx₁ : x.1.im = 0 := hr.1
    have ht' : along t x ∈ plane R := ⟨show ((t:ℂ)*x.1).im = 0 by simp [hx₁],hr.2⟩
    rw [uIcc_of_le zero_le_one] at ht
    change (x.1 * f (along t x)).im = 0
    simp [hx₁,hf _ (within ht hx) ht']
  · rw [intervalIntegral.integral_undef h]; rfl

theorem Datum.extend (hu : Datum s (plane R) u) (hv : Datum s (plane R) v) :
    Datum s (plane R) (fun i => Jets.extend (u i) (v i)) := by
  refine ⟨hu.tame.extend hv.tame,?_⟩
  obtain ⟨a,ha⟩ := Scale.uniform.mp (hu.real.and hv.real)
  refine Scale.uniform.mpr ⟨a,?_⟩
  filter_upwards [ha] with i hi x hx hr
  have hm : ‖((0:ℂ),x.2)‖ < s.size a i := by
    simpa [Prod.norm_def] using (norm_snd_le x).trans_lt hx
  have he := (hi _ hm).1 ⟨scalar.zero_mem,hr.2⟩
  rw [Jets.extend,Complex.add_im,he,zero_add]
  exact real_integral (fun y hy => (hi _ (mem_ball_zero_iff.mp hy)).2)
    (mem_ball_zero_iff.mpr hx) hr

theorem derivative_extend (hu : Tame s u) (hv : Tame s v) :
    ∀ᶠ z in (s.space (ℂ × P)).l, D (axis P) (extend (u z.1) (v z.1)) z.2 = v z.1 z.2 := by
  obtain ⟨a,ha⟩ := Scale.uniform.mp (hu.diff.and hv.diff)
  refine Scale.uniform.mpr ⟨a,?_⟩
  filter_upwards [ha] with i hi x hx
  exact (extend_diff (p := (0:P)) (r := s.size a i) (f := u i) (g := v i)
    (fun y hy => (hi y (mem_ball_zero_iff.mp hy)).1)
    (fun y hy => (hi y (mem_ball_zero_iff.mp hy)).2) (mem_ball_zero_iff.mpr hx)).2

end
end Tidal.Strip
