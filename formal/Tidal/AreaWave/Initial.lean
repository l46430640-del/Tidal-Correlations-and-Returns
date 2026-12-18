import Tidal.AreaWave.Control

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! The eight initial functions in areal radius, normalized to t = 0.
The wave integral in the new unknowns is exactly 4r times the given one. -/

def data (r : ℝ) (q : Weaver.Data) (x : ℝ) :=
  pack (log (r*√(q.α x))) (2*q.β x-2*log r-log 2)
    (-2*r*q.Ur x) (2*(r*√(q.α x))*deriv q.U x)
    (-exp (2*q.U x)*q.Ar x) (exp (2*q.U x)*√(q.α x)*deriv q.A x)

variable {q : Weaver.Data} {r : ℝ} (h : Admissible r q)
include h

theorem data_smooth : ContDiff ℝ ∞ (data r q) := by
  have hp := h.lapse
  have hp' (x) : q.α x ≠ 0 := (hp x).ne'
  have hq (x) : r*√(q.α x) ≠ 0 := (mul_pos h.radius (sqrt_pos.2 (hp x))).ne'
  have hα := h.α.1
  have hβ := h.β.1
  have hU := h.U.1
  have hP := h.Ur.1
  have hV := h.Ar.1
  have h₁ : ContDiff ℝ ∞ (deriv q.U) := (h.U.1.of_le (by simp)).deriv'
  have h₂ : ContDiff ℝ ∞ (deriv q.A) := (h.A.1.of_le (by simp)).deriv'
  have h₃ : ContDiff ℝ ∞ (fun x => log (r*√(q.α x))) :=
    (contDiff_const.mul (hα.sqrt hp')).log hq
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp only [data,pack,Fin.reduceFinMk,Matrix.cons_val] <;> fun_prop

omit h in
theorem d_period {g : ℝ → ℝ} (h : periodic g) : Function.Periodic (deriv g) 1 := by
  intro x
  have e := iteratedDeriv_comp_add_const 1 g 1
  rw [show (fun y => g (y+1)) = g from funext h.2,iteratedDeriv_one] at e
  exact congrFun e.symm x

theorem data_period : Function.Periodic (data r q) 1 := by
  intro x
  simp only [data,h.α.2 x,h.β.2 x,h.U.2 x,h.Ur.2 x,h.Ar.2 x,d_period h.U x,d_period h.A x]

theorem init_a (x : ℝ) : a (fixed (data r q)) (0,x) = r*√(q.α x) :=
  exp_log (mul_pos h.radius (sqrt_pos.2 (h.lapse x)))

omit h in
theorem exp4 (x : ℝ) : exp (4*x) = exp (2*x)^2 := by
  rw [sq,← exp_add,show 4*x=2*x+2*x by ring]

def starts (r : ℝ) (q : Weaver.Data) (v : Sheet) (x : ℝ) : Prop :=
  l v (0,x) = log (r*√(q.α x)) ∧ b v (0,x) = 2*q.β x-2*log r-log 2 ∧
  w v (0,x) = -2*r*q.Ur x ∧ y v (0,x) = 2*(r*√(q.α x))*deriv q.U x ∧
  u v (0,x) = -exp (2*q.U x)*q.Ar x ∧
  z v (0,x) = exp (2*q.U x)*√(q.α x)*deriv q.A x

omit h in
theorem init_values {v : Sheet} {x : ℝ} (he : v (0,x) = data r q x) : starts r q v x := by
  simp only [starts,l,b,w,y,u,z,he,data,pack,Matrix.cons_val]
  exact ⟨trivial,trivial,by ring,by ring,by ring,by ring⟩

theorem weighted (x : ℝ) :
    wave (fixed (data r q)) (0,x) = 4*r*q.energy r x := by
  obtain ⟨_,_,hw,hy,hu,hz⟩ := init_values (q := q) (r := r)
    (v := fixed (data r q)) (x := x) rfl
  have hr := h.radius
  have ha := sqrt_pos.mpr (h.lapse x)
  rw [wave,E,init_a h,hw,hy,hu,hz,Weaver.Data.energy,Weaver.h,exp4]
  field_simp
  ring

theorem charge : 0 < initialWave (data r q) := by
  obtain ⟨c,hc⟩ := h.energy
  have he : Function.Periodic (fun x => wave (fixed (data r q)) (0,x)) 1 := by
    intro x
    simp only [wave,E,a,l,w,y,u,z,fixed,data_period h x]
  have he' := he.intervalIntegral_add_eq 0 c
  rw [zero_add] at he'
  unfold initialWave mean
  rw [he']
  simp only [weighted h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact mul_pos (mul_pos (by norm_num) h.radius) hc

theorem constrained (x : ℝ) :
    a (fixed (data r q)) (0,x)*deriv (fun s => data r q s 1) x +
    J (fixed (data r q)) (0,x) = 0 := by
  obtain ⟨_,_,hw,hy,hu,hz⟩ := init_values (q := q) (r := r)
    (v := fixed (data r q)) (x := x) rfl
  have hb : deriv (fun s => data r q s 1) x = 2*deriv q.β x :=
    (((((h.β.1.differentiable (by simp) x).hasDerivAt).const_mul 2).sub_const (2*log r)).sub_const
      (log 2)).deriv
  rw [init_a h,hb,h.constraint x,J,hw,hy,hu,hz,exp4]
  have hr := h.radius
  field_simp
  ring

theorem prepare : ∃ B, Data (data r q) B := by
  obtain ⟨B,hB⟩ := March.prepare (data_smooth h) one_pos (data_period h)
  exact ⟨B,hB,constrained h,charge h⟩

end
end Tidal.AreaWave
