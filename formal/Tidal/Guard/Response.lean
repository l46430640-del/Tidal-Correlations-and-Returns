import Tidal.Guard.Quadratic
import Tidal.Guard.Beam

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics Precision Cost
open scoped Matrix Classical

variable {x y p q f r e : ℝ}

-- The Frobenius norm of the square, not the square of the norm,
-- enters the first variation. Its sixth moment suffices.
private theorem sizes (hx : 0 < x) (hq : 0 ≤ q) (hf : 0 ≤ f)
    (he : 0 ≤ e) (hc : f ≤ x^3) (hd : q ≤ x^2) (hs : q^3 ≤ e^3*f^2)
    (ht : q^3 ≤ e^2*f^2)
    (hm : p^6 ≤ 2*x^6*f^2) :
    q ≤ e*x^2 ∧ p*q ≤ 2*e*x*f ∧ q^2 ≤ e*x*f := by
  have hu : q ≤ e*x^2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    refine hs.trans ?_
    rw [mul_pow,← pow_mul,show 2*3 = 3*2 from rfl,pow_mul]
    gcongr
  refine ⟨hu,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (2*x^6*f^2)*(e^3*f^2)^2 := by rw [show q^6 = (q^3)^2 by ring]; gcongr
      _ ≤ _ := by
        linarith only [show 0 ≤ e^6*x^6*f^6 by positivity]
  apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
  calc
    _ = q^3*q := by ring
    _ ≤ e^2*f^2*x^2 := by gcongr
    _ = _ := by ring

private theorem small_cubic (hx : 0 < x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hu : y ≤ x) (hd : y*x ≤ r*q) (hs : y*x ≤ q)
    (h₁ : p*q ≤ 2*e*x*f) (h₂ : q^2 ≤ e*x*f) :
    3*p*y+3*x*y^2+y^3 ≤ r*(10*e)*f := by
  have h₃ : p*y ≤ r*(2*e)*f := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_left hd hp,mul_le_mul_of_nonneg_left h₁ hr]
  have h₄ : x*y^2 ≤ r*e*f := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul hd hs (by positivity) (by positivity),mul_le_mul_of_nonneg_left h₂ hr]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hu (sq_nonneg y)]

variable {M N : Mat}

structure Response (M N : Mat) (r h : ℝ) : Prop where
  shift : ‖invariant N-invariant M‖ ≤ r*(1+h)*‖invariant M‖
  lower : (1-r)*max (1/16) (1-h)*‖invariant M‖ ≤ ‖invariant N‖
  drift : ‖cubic N-cubic M‖ ≤ r*h*‖cubic M‖

theorem Moments.response (b : Moments M) (hq : 0 < ‖invariant M‖)
    (he : 0 ≤ e) (hs : 6 ≤ e^3*‖special M‖) (ht : 6 ≤ e^2*‖special M‖)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : weight (M-N) ≤ r*clearance M) :
    Response M N r (10*e) := by
  have hx : 0 < weight M := sqrt_pos.mpr (hq.trans_le (shadow M))
  have hs' (v : ℝ) (hw : 6 ≤ v*‖special M‖) : ‖invariant M‖^3 ≤ v*‖cubic M‖^2 := by
    change 6 ≤ v*‖6*cubic M^2/invariant M^3‖ at hw
    rw [norm_div,norm_pow,norm_mul,norm_pow,Complex.norm_ofNat,
      ← mul_div_assoc,le_div_iff₀ (by positivity)] at hw
    linarith only [hw]
  have hm : weight (M^2)^6 ≤ 2 * weight M^6 * ‖cubic M‖^2 := by
    simp only [show 6 = 2*3 from rfl,pow_mul,square]
    exact b.2
  obtain ⟨hc,h₁,h₂⟩ := sizes hx hq.le (norm_nonneg _) he (cubic_bound M)
    (by rw [square]; exact shadow _) (hs' _ hs) (hs' _ ht) hm
  obtain ⟨ha,hb⟩ := quadratic (h := 10*e) (by positivity) hx hc (by linarith) hr hr' hd
  refine ⟨ha,hb,?_⟩
  have hc' := (small_clearance M hx hc).2
  have hy := hd.trans (mul_le_of_le_one_left (clearance_nonneg _) hr')
  have hh := cubic_error M (M-N)
  rw [sub_sub_cancel] at hh
  refine hh.trans (small_cubic hx (sqrt_nonneg _) (sqrt_nonneg _) hq.le hr
    (hy.trans ((clearance_bound _).trans (mul_le_of_le_one_left hx.le (by norm_num)))) ?_
    ((mul_le_mul_of_nonneg_right hy hx.le).trans hc') h₁ h₂)
  exact (mul_le_mul_of_nonneg_right hd hx.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc' hr)

end
end Tidal.Guard
