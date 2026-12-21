import Tidal.Rigidity.Quadratic

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t : ℝ}
open Tidal.Frame
variable {θ : ℝ}

/-- At a length peak the magnetic power strictly exceeds the electric one,
even far from a Kasner regime. -/
def excess (H n p J W E : ℝ) := (H^2-E+W^2)*E-n*J*(H*J+W*p)
variable {H n p J W E : ℝ}

/-- Retain the twist and the square of the area. The signs of p and J
may be reversed simultaneously without changing the left hand side. -/
theorem squares {φ : ℝ} (hc : 4*n*(H-n) = E+φ) (hd : E = p^2+J^2) :
    let b := 2*n*p-E
    let y := W-J
    n*(4*excess H n p J W E-(φ+3*(W^2-J^2))*E) =
      (H-n+p)*(φ*E+b^2)+n*((b-J*y)^2+p^2*y^2) := by
  dsimp only [excess]
  rw [show φ = 4*n*(H-n)-E by linarith only [hc],hd]
  ring

theorem margin {φ : ℝ} (hn : 0 < n) (hm : n < H) (he : 0 < E)
    (hc : 4*n*(H-n) = E+φ) (hf : 0 < φ) (hd : E = p^2+J^2) :
    (φ+3*(W^2-J^2))*E < 4*excess H n p J W E := by
  have hs (p J : ℝ) (h : E = p^2+J^2) (hp : 0 ≤ p) :
      (φ+3*(W^2-J^2))*E < 4*excess H n p J W E := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hn.le
    rw [squares hc h]
    have := sub_pos.mpr hm
    positivity
  rcases le_total 0 p with hp|hp
  · exact hs p J hd hp
  have hu := hs (-p) (-J) (by rwa [neg_sq,neg_sq]) (neg_nonneg.mpr hp)
  unfold excess at hu ⊢
  linarith only [hu]

theorem excess_pos (hn : 0 < n) (hm : n < H) (he : 0 < E)
    (hc : E < 4*n*(H-n)) (hd : E = p^2+J^2) (hw : J^2 ≤ W^2) :
    0 < excess H n p J W E := by
  have hf := sub_pos.mpr hc
  have h := margin (W := W) hn hm he (by ring) hf hd
  linarith only [h,mul_pos (add_pos_of_pos_of_nonneg hf (mul_nonneg
    (show (0:ℝ) ≤ 3 by norm_num) (sub_nonneg.mpr hw))) he]

open Rigidity

theorem separation (ht : o.a ≤ t) :
    (o.φ t+3*o.R t^2)*o.e t < a₀ o t-a₂ o t := by
  have he : 0 < o.e t :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have hw : wall o t^2-o.j t^2 = o.R t^2 := by
    rw [Orbit.j,wall,mul_pow,mul_pow,cosh_sq]; ring
  have h := margin (o.npos ht) (o.n_lt ht) he (o.constraint ht)
    (o.φpos ht) (p := o.p t) (J := o.j t) (W := wall o t) rfl
  rw [hw] at h
  unfold a₀ a₂ evenPart
  unfold excess at h
  linarith only [h]

theorem dominance (ht : o.a ≤ t) : 3*o.e t^2 < a₀ o t := by
  have he : 0 < o.e t :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos (o.rpos ht))).mp (o.amp_pos ht)
  have := o.φpos ht
  exact sub_pos.mp (lt_trans (by positivity) (separation ht))

end
end Tidal.Surge
