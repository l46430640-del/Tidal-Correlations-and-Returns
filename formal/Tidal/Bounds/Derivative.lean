import Tidal.Bounds.Tame

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : α → X → E}

theorem Scale.enlarge (s : Scale α) (a C : ℝ) :
    ∀ᶠ i in s.l, C * s.size (a-1) i ≤ s.size a i := by
  simpa only [sub_add_cancel] using s.absorb C (a-1)

namespace Tame

theorem gradient_bound (hf : Tame s f) :
    Bounded (s.space X) (fun z => fderiv ℂ (f z.1) z.2) := by
  obtain ⟨u,v,h⟩ := uniform.mp hf
  refine ⟨v-(u-1),Scale.uniform.mpr ⟨u-1,?_⟩⟩
  filter_upwards [h,s.enlarge u 2] with i hi he x hx
  have hr : ‖x‖ + s.size (u-1) i < s.size u i := by linarith
  change ‖fderiv ℂ (f i) x‖ ≤ s.size (v-(u-1)) i
  rw [Scale.minus]
  exact Disk.cauchy_ball (s.pos _ _) (s.pos _ _).le hr
    (fun _ hy => (hi _ (mem_ball_zero_iff.mp hy)).1)
    (fun _ hy => (hi _ (mem_ball_zero_iff.mp hy)).2)

theorem variation (hf : Tame s f) (k : ℝ) :
    ∀ᶠ z in (s.space X).l, ‖f z.1 z.2 - f z.1 0‖ ≤ s.size k z.1 := by
  obtain ⟨b,hb⟩ := hf.gradient_bound
  obtain ⟨a,ha⟩ := Scale.uniform.mp (hf.diff.and hb)
  filter_upwards [Scale.lift X ha, s.small X a, s.small X (k-b)] with z hz ha' hb'
  have hm := (convex_ball (0:X) (s.size a z.1)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (f := f z.1) (C := s.size b z.1)
    (fun _ hy => (hz _ (mem_ball_zero_iff.mp hy)).1)
    (fun _ hy => (hz _ (mem_ball_zero_iff.mp hy)).2)
    (mem_ball_self (s.pos _ _)) (mem_ball_zero_iff.mpr ha')
  rw [sub_zero,mul_comm] at hm
  rw [Scale.minus] at hb'
  exact hm.trans ((le_div_iff₀ (s.pos _ _)).mp hb'.le)

theorem apart (hf : Tame s f) (hu : Away s (fun i => f i 0)) :
    Away (s.space X) (fun z => f z.1 z.2) := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨a-1,?_⟩
  filter_upwards [Scale.lift X ha, hf.variation (a-1), Scale.lift X (s.enlarge a 2)]
    with z hz he hi
  change s.size (a-1) z.1 ≤ ‖f z.1 z.2‖
  have h := norm_sub_norm_le (f z.1 0) (f z.1 z.2)
  rw [norm_sub_rev] at h
  linarith

theorem derivative [FiniteDimensional ℂ X] [CompleteSpace E] (hf : Tame s f) (v : X) :
    Tame s (fun i x => fderiv ℂ (f i) x v) := by
  obtain ⟨a,ha⟩ := Scale.uniform.mp hf.diff
  obtain ⟨b,hb⟩ := hf.gradient_bound
  constructor
  · refine Scale.uniform.mpr ⟨a,?_⟩
    filter_upwards [ha] with i hi x hx
    exact Disk.variation _ isOpen_ball
      (fun _ hy => hi _ (mem_ball_zero_iff.mp hy)) (mem_ball_zero_iff.mpr hx)
  · refine ⟨b+1,?_⟩
    filter_upwards [hb,(s.space X).absorb ‖v‖ b] with z hz he
    refine ((fderiv ℂ (f z.1) z.2).le_opNorm v).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans he

end Tame

variable {u v : α → X → ℂ}

theorem Tame.spatial [FiniteDimensional ℂ X] (hu : Tame s u) (e : X) :
    Tame s (fun i => Jets.D e (u i)) := hu.derivative e

theorem Tame.inv (hu : Tame s u) (hne : Away s (fun i => u i 0)) :
    Tame s (fun i x => (u i x)⁻¹) :=
  ⟨(hu.diff.and (hu.apart hne).ne).mono fun _ h => h.1.inv h.2,(hu.apart hne).inv⟩

theorem Tame.div (hu : Tame s u) (hv : Tame s v) (hne : Away s (fun i => v i 0)) :
    Tame s (fun i x => u i x / v i x) := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv hne)

theorem Tame.iterate [FiniteDimensional ℂ X] (hu : Tame s u) (e : X) (n : ℕ) :
    Tame s (fun i => (Jets.D e)^[n] (u i)) := by
  induction n with
  | zero => exact hu
  | succ n ih => simp only [Function.iterate_succ_apply']; exact ih.spatial _

end
end Tidal.Bounds
