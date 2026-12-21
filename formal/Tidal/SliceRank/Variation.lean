import Tidal.SliceRank.Triple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

open Complex (I)

def drift (g f z Z A B C a b c : ℂ) :=
  (f*z^2+g*(2*z*Z))*(A+B*z+C*z^2)+g*z^2*(a+(b*z+B*Z)+(c*z^2+C*(2*z*Z)))

theorem variation {g A B C : ℝ → ℝ} {w : ℝ → ℂ} {f a b c : ℝ}
    (hg : HasDerivAt g f t) (hw : HasDerivAt w z t)
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) (hc : HasDerivAt C c t) :
    HasDerivAt (fun u => (g u:ℂ)*w u^2*((A u:ℂ)+B u*w u+C u*w u^2))
      (drift (g t) f (w t) z (A t) (B t) (C t) a b c) t := by
  convert! (hg.ofReal_comp.mul (hw.pow 2)).mul
    ((ha.ofReal_comp.add (hb.ofReal_comp.mul hw)).add (hc.ofReal_comp.mul (hw.pow 2))) using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,drift]
  push_cast
  ring

theorem parts (hz : ‖z‖ = 1) :
    (z.re:ℂ)+I*z.im = z ∧ (z.re:ℂ)*z = (z^2+1)/2 ∧ I*z.im*z = (z^2-1)/2 := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have h₁ : (z.re:ℂ)+I*z.im = z := by rw [mul_comm,Complex.re_add_im]
  have h₂ : (z.re:ℂ)-I*z.im = conj z := by apply Complex.ext <;> simp
  rw [← h₂] at h
  refine ⟨h₁,?_,?_⟩
  · linear_combination z/2*h₁ + 1/2*h
  linear_combination z/2*h₁ - 1/2*h

theorem radial_rate (hz : ‖z‖ = 1) (g H p A B C a b c : ℝ) :
    drift g ((4*(H:ℂ)-2*p*z.re)*g) z (-I*p*z.im*z) A B C a b c =
      g*z^2*(radial H p A B C a b c).eval z := by
  obtain ⟨_,h₁,h₂⟩ := parts hz
  rw [show -I*p*z.im*z = -(p:ℂ)*(I*z.im*z) by ring,h₂]
  simp only [Cubic.eval,radial,drift]
  push_cast
  linear_combination -2*(p:ℂ)*g*z*((A:ℂ)+B*z+C*z^2)*h₁

theorem angular_rate (hz : ‖z‖ = 1) (g W J A B C : ℝ) :
    drift g (-2*(J:ℂ)*z.im*g) z (-I*(W-J*z.re)*z) A B C 0 0 0 =
      -I*g*z^2*(angular W J A B C).eval z := by
  obtain ⟨_,h₁,h₂⟩ := parts hz
  have hi : (z.im:ℂ)*z = -I*((z^2-1)/2) := by
    rw [← h₂,← mul_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  rw [show -I*(W-J*z.re)*z = -I*(W*z-J*((z.re:ℂ)*z)) by ring,h₁]
  simp only [Cubic.eval,angular,drift]
  push_cast
  linear_combination -2*(J:ℂ)*g*z*((A:ℂ)+B*z+C*z^2)*hi

end
end Tidal.SliceRank
