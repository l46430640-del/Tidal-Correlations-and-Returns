import Tidal.Frame.Coframe

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame
open scoped Classical Matrix

/-! The angular displacement of the maximum, exactly. -/

def offset (θ : ℝ) := log |tan (θ/2)|
def ξ (s θ : ℝ) := s+offset θ
def height (s θ : ℝ) := 1/cone s θ

variable {θ : ℝ} (h : sin θ ≠ 0)
include h

theorem half_angle :
    exp (offset θ) = |sin θ|/(1+cos θ) ∧ exp (-offset θ) = (1+cos θ)/|sin θ| := by
  have h₁ : 0 < 1+cos θ := by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_ne_zero h]
  have hc : 1+cos θ = 2*cos (θ/2)^2 := by
    linarith only [show cos θ = 2*cos (θ/2)^2-1 by
      simpa only [show 2*(θ/2) = θ by ring] using cos_two_mul (θ/2)]
  have hs : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    simpa only [show 2*(θ/2) = θ by ring] using sin_two_mul (θ/2)
  have hp : cos (θ/2) ≠ 0 := fun he => h (by rw [hs,he,mul_zero])
  have he : |tan (θ/2)| = |sin θ|/(1+cos θ) := by
    rw [← abs_of_pos h₁,← abs_div,hs,hc,tan_eq_sin_div_cos]
    congr 1
    field_simp
  rw [exp_neg,offset,he,exp_log (div_pos (abs_pos.mpr h) h₁),inv_div]
  exact ⟨rfl,rfl⟩

theorem shift :
    |sin θ| * cosh (offset θ) = 1 ∧ |sin θ| * sinh (offset θ) = -cos θ := by
  have h₁ : 0 < 1+cos θ := by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_ne_zero h]
  have h₂ := abs_pos.mpr h
  obtain ⟨he,hf⟩ := half_angle h
  rw [cosh_eq,sinh_eq,he,hf]
  constructor <;> field_simp <;> rw [sq_abs] <;> linarith [sin_sq_add_cos_sq θ]

theorem shifted (s : ℝ) :
    cone s θ = |sin θ| * cosh (ξ s θ) ∧
    tilt s θ = tanh (ξ s θ) ∧ |spin s θ| = 1/cosh (ξ s θ) := by
  obtain ⟨hc,hs⟩ := shift h
  have he : cone s θ = |sin θ| * cosh (ξ s θ) := by
    rw [ξ,cosh_add,cone]
    linear_combination -cosh s*hc-sinh s*hs
  have ha := abs_pos.mpr h
  have hb := cosh_pos (ξ s θ)
  refine ⟨he,?_,?_⟩
  · rw [tilt,he,tanh_eq_sinh_div_cosh]
    field_simp
    rw [ξ,sinh_add]
    linear_combination -sinh s*hc-cosh s*hs
  rw [spin,abs_div,abs_of_pos (cone_pos ..),he]
  field_simp

theorem maximum (s : ℝ) :
    height s θ ≤ 1/|sin θ| ∧ (height s θ = 1/|sin θ| ↔ ξ s θ = 0) := by
  rw [height,(shifted h s).1]
  have ha := abs_pos.mpr h
  by_cases hz : ξ s θ = 0
  · simp [hz]
  have hl := one_div_lt_one_div_of_lt ha
    (lt_mul_of_one_lt_right ha (one_lt_cosh.mpr hz))
  exact ⟨hl.le,iff_of_false hl.ne hz⟩

variable {o : Orbit} {t : ℝ}

omit h in
theorem length_sq (o : Orbit) (t θ : ℝ) :
    U o t θ^2 = height (o.s t) θ := by
  rw [U,div_pow,root_sq,one_pow,height]

omit h in
theorem derivative (ht : o.a ≤ t) (θ : ℝ) :
    HasDerivAt (fun y => height (o.s y) θ) (-o.p t*tilt (o.s t) θ*height (o.s t) θ) t := by
  have hc := cone_pos (o.s t) θ
  convert! ((dcone (o.flow _ ht).hs (hasDerivAt_const t θ)).inv hc.ne') using 1
  · funext u; rw [height,one_div]; rfl
  simp only [height,tilt]
  field_simp
  ring

theorem peak (ht : o.a ≤ t) (hp : o.p t ≠ 0) (hz : ξ (o.s t) θ = 0) :
    let Y := fun y => height (o.s y) θ
    Y t = 1/|sin θ| ∧ (∀ y, Y y ≤ Y t) ∧
      HasDerivAt Y 0 t ∧ HasDerivAt (fun y => -o.p y*tilt (o.s y) θ*Y y)
        (-(o.p t)^2*Y t) t ∧ -(o.p t)^2*Y t < 0 := by
  have hy := (maximum h (o.s t)).2.mpr hz
  obtain ⟨_,hu,hv⟩ := shifted h (o.s t)
  rw [hz,tanh_zero] at hu
  rw [hz,cosh_zero,div_one] at hv
  have hs : spin (o.s t) θ^2 = 1 := by rw [← sq_abs,hv,one_pow]
  have hd := derivative ht θ
  rw [hu,mul_zero,zero_mul] at hd
  refine ⟨hy,fun y => (maximum h _).1.trans hy.ge,hd,?_,?_⟩
  · convert! (((o.flow _ ht).hp.neg.mul (dtilt (o.flow _ ht).hs
      (hasDerivAt_const t θ))).mul hd) using 1
    simp only [Pi.neg_apply,Pi.mul_apply,hu,hs]
    ring
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hp))
    (one_div_pos.mpr (cone_pos ..))

end
end Tidal.Taub
