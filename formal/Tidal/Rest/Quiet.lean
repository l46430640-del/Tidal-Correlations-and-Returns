import Tidal.Rest.Clock
import Tidal.Still.Zero

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! The exceptional geodesics and the area normals obey the
same estimates. Keep the sine in the bound until localization. -/

structure Quiet (o : Orbit) (θ : ℝ → ℝ) (v : ℝ → Velocity) : Prop extends Clock o θ v where
  drift : ∀ t u, 0 ≤ t → t ≤ u → |θ u-θ t| ≤ budget o t
  still : ∀ t ≥ 0, (v t).x = 0 ∧ (v t).y = 0 ∧ |sin (θ t)| * |(v t).b| ≤ 4*budget o t

variable {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity} {t c C : ℝ}

theorem stationary (h : o.a = 0) (x : ℝ) : Quiet o (fun _ => x) (fun _ => still) := by
  refine ⟨normal_clock h x,?_,?_⟩
  · intro t _ _ _
    rw [sub_self,abs_zero]; exact (reach_pos _).le
  intro t _
  refine ⟨rfl,rfl,?_⟩
  simp only [still,abs_zero,mul_zero]
  exact (mul_pos (by norm_num) (reach_pos _)).le

theorem scale_bound (ht : o.a ≤ t) (x : ℝ) :
    |sin x| * Uniqueness.scale o t ≤ 2*Frame.base o t x := by
  have hs := Uniqueness.scale_pos ht
  have hb := base_pos ht x
  have hh := cosh_pos (o.s t)
  have he : sin x^2 ≤ 2*(1-cos x*tanh (o.s t)) := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) (Uniqueness.abs_tanh (o.s t)).le 2
    rw [sq_abs,one_pow] at ha
    linarith only [sin_sq_add_cos_sq x,ha,sq_nonneg (cos x-tanh (o.s t))]
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow,sq_abs,Uniqueness.scale,Frame.base,mul_pow,sq_sqrt hh.le,root_sq]
  have h : sin x^2*cosh (o.s t) ≤ 4*cone (o.s t) x := by
    rw [tanh_eq_sinh_div_cosh] at he
    field_simp at he
    have hp := cone_pos (o.s t) x
    unfold cone at hp ⊢
    linarith only [he,hp]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (o.R t*√(o.φ t)))]

theorem exceptional (h : Tail o C) (hv : Geodesic o θ v) (hm : ¬ moving o c (θ 0) (v 0)) :
    Quiet o θ v := by
  let p := Particle.reduce o θ v
  let a := given o c (θ 0) (v 0)
  have hp := hv.flight c
  obtain ⟨q,hq⟩ := arrives h hp
  have he : endpoint o a (p 0) = q :=
    (hq.tends.congr' ((eventually_ge_atTop 0).mono fun _ hi => hp.eq hi)).limUnder_eq
  change ¬(a.m ≠ 0 ∨ a.k ≠ 0 ∨ endpoint o a (p 0) 1 ≠ 0) at hm
  rw [he] at hm
  push Not at hm
  refine ⟨falling hv,fun _ _ ht hu => (hp.causal h (hv.zero.le.trans ht) hu).trans
    (sub_le_self _ (reach_pos _).le),?_⟩
  intro t ht
  have hx := hv.zero.le.trans ht
  have hs := Uniqueness.scale_pos hx
  have hb := base_pos hx (θ t)
  have hr : v t = frameAt o a t (θ t) (p t 1) := hv.representation c ht
  have hρ := tendsto_pi_nhds.mp hq.tends 1
  rw [hm.2.2] at hρ
  have hl : |Uniqueness.vertical o p t| ≤ 2*budget o t := by
    apply (Still.transverse hp hm.1 hm.2.1 hρ ht).trans
    have hu : o.R t / o.h t ≤ exp (-(o.T t/2)) := by
      rw [div_le_iff₀ (o.hpos hx),mul_comm]
      exact (h.speed hx).trans (mul_le_mul_of_nonneg_right (o.n_lt hx).le (exp_pos _).le)
    unfold Tidal.Data.budget reach
    linarith only [hu]
  rw [hr]
  simp only [frameAt,Sky.L,hm.1,hm.2.1,mul_zero,sub_zero,zero_div,true_and]
  rw [Uniqueness.vertical,abs_div,abs_of_pos hs,div_le_iff₀ hs] at hl
  rw [abs_div,abs_of_pos hb,← mul_div_assoc,div_le_iff₀ hb]
  change |p t 1| ≤ 2*budget o t*Uniqueness.scale o t at hl
  unfold Tidal.Data.budget at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg (sin (θ t))),
    mul_le_mul_of_nonneg_right (scale_bound hx (θ t)) (reach_pos (o.T t)).le]

end
end Tidal.Rest
