import Tidal.Belt.Depth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

open Liouville Particle.Sky
variable {ι : Type} {s : Scale ι} {o : Orbit} {m : Mark} {p : ℝ → Plane}
  {τ : ι → ℝ} {H : s.K} {X : ℝ}

theorem tail (h : Start o X t) (x : ℝ) :
    exp (X/2)*o.φ t*cone (o.s t) x ≤ 2*exp (-(X/8)) := by
  have he := exp_le_exp.mpr h.cool
  rw [logTwist,exp_log (o.φpos h.active)] at he
  have hc : cone (o.s t) x ≤ 2*exp (X/8) := by
    refine (cone_upper ..).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr ((le_abs_self _).trans h.center),
      exp_le_exp.mpr ((neg_le_abs _).trans h.center)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (exp_pos _).le) hc
    (cone_pos ..).le (by positivity)).trans_eq ?_
  rw [← exp_add,mul_left_comm,← exp_add]
  congr 2
  ring

theorem cancel (ht : o.a ≤ t) (X : ℝ) (m : Mark) (p : ℝ → Plane) :
    exp (X/2)*o.φ t*cone (o.s t) (p t 0) / packet o m p t ^ 2 =
      exp (2*o.T t+X/2)*Optics.amp (velocity o m p t)^2 := by
  have hr := o.rpos ht
  have he : exp (2*o.T t) = (o.R t^2)⁻¹ := by
    rw [two_mul,exp_add,← o.area_eq ht,exp_neg,inv_pow,inv_inv,sq]
  rw [exp_add,he]
  simp only [Optics.amp,Particle.velocity,frameAt,one_div,inv_div,packet,Tidal.Frame.base,div_pow,mul_pow,
    Tidal.Frame.root_sq,sq_sqrt (o.φpos ht).le]
  field_simp

theorem suppression (h : Traveller o m p C) (r : Local s o τ H) (κ : ℝ) :
    Read s (fun i => exp (4*(o.T (τ i)+κ)+s.height i)*
      Optics.amp (velocity o m p (τ i))^4) 0 := by
  have hz : Read s (fun i => exp (s.height i/2)*o.φ (τ i)*cone (o.s (τ i)) (p (τ i) 0)) 0 := by
    have hh := (Read.two s).mul (tiny (s := s) (f := fun i => s.height i/8)
      (by norm_num : (0:ℝ)<1/8) (.of_forall fun _ => by linarith))
    rw [mul_zero] at hh
    refine squeezed hh ?_
    filter_upwards [r.starts] with i hi
    rw [abs_of_pos (mul_pos (mul_pos (exp_pos _) (o.φpos hi.active)) (cone_pos ..))]
    exact tail hi _
  obtain ⟨w,hw,he⟩ := h.energy r r.initial
  have hl := (Read.const s (exp (4*κ))).mul ((hz.div (he.pow 2) (pow_ne_zero 2 hw.ne')).pow 2)
  rw [zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero] at hl
  refine hl.congr ?_
  filter_upwards [r.starts] with i hi
  rw [cancel hi.active,mul_pow,sq,← exp_add,← mul_assoc,← exp_add,← pow_mul]
  congr 2
  ring

end
end Tidal.Belt
