import Tidal.SliceRank.Squares

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

theorem slope_pos (hn : 0 < n) (he : E = p^2+J^2) (he' : 0 < E)
    (ht : E < 4*n*(H-n)) (hp : 0 ≤ p) :
    0 < slope H n p W J E := by
  have hb := pos_of_mul_pos_right (he'.trans ht) (by positivity : 0 ≤ 4*n)
  let v := (8*(H-n)+18*p)*((H-n)*E+n*p^2)+2*(4*n*(H-n)-E)*E
  have hv : 0 < v := by
    have hf := sub_pos.mpr ht
    unfold v
    positivity
  rcases le_total 0 (J*W) with hw|hw
  · have hh : slope H n p W J E = v + 12*E^2 + 18*E*(J*W)
        + 4*(n*p-J*W)^2 + 4*(n*p)^2 + 4*(J*W)^2 + 8*p^2*W^2 := by
      unfold slope v
      linear_combination 8*W^2*he
    rw [hh]
    positivity
  have hh : slope H n p W J E = v + 8*(n*p)^2 + 8*n*p*(-(J*W)) +
      E/8*(15*E+81*p^2+(8*W+9*J)^2) := by
    unfold slope v
    linear_combination 81*E/8*he
  rw [hh]
  have := neg_nonneg.mpr hw
  positivity

theorem angular_pos (hn : 0 < n) (he : E = p^2+J^2) (he' : 0 < E)
    (ht : E < 4*n*(H-n)) (hw : |J| < W) (hp : 0 ≤ p) :
    0 < (M H n p W J E).pole := by
  rw [angular_factor he]
  exact mul_pos (by linarith only [(abs_lt.mp hw).1]) (slope_pos hn he he' ht hp)

theorem witness (hn : 0 < n) (he : E = p^2+J^2) (he' : 0 < E)
    (ht : E < 4*n*(H-n)) (hw : |J| < W) :
    ((z = -1 ∧ 0 ≤ p) ∨ (z = 1 ∧ p ≤ 0)) →
      0 < ((L H n p W J E).eval z * conj ((M H n p W J E).eval z)).re := by
  rintro (⟨rfl,hp⟩|⟨rfl,hp⟩)
  · rw [Cubic.north,Cubic.north,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact mul_pos (radial_pos hn he he' ht hw hp) (angular_pos hn he he' ht hw hp)
  have hi : E = (-p)^2+(-J)^2 := by simpa using he
  have hw' : |-J| < W := by simpa using hw
  obtain ⟨h₁,h₂⟩ := opposite H n p W J E (-1)
  rw [neg_neg] at h₁ h₂
  rw [← h₁,← h₂,Cubic.north,Cubic.north,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re]
  exact mul_pos (radial_pos hn hi he' ht hw' (neg_nonneg.mpr hp))
    (angular_pos hn hi he' ht hw' (neg_nonneg.mpr hp))

end
end Tidal.SliceRank
