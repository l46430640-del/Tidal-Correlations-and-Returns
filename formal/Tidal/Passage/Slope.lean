import Tidal.Passage.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}
open Rigidity

def gate (H p x : ℝ) := 2*H-p*x

theorem quotient_bound {p P H G D ε : ℝ} (hv : 0 < P) (hv' : P ≤ H) (hh : 0 < H) (he : 0 ≤ ε)
    (hg : H/2 ≤ G) (hd : H ≤ D)
    (hp : |p-P| ≤ 2*ε*P) (hq : |G-D| ≤ 2*ε*H) :
    |p/G-P/D| ≤ 8*ε := by
  have ha := (half_pos hh).trans_le hg
  have hb := hh.trans_le hd
  rw [div_sub_div _ _ ha.ne' hb.ne',abs_div,abs_of_pos (mul_pos ha hb),div_le_iff₀ (mul_pos ha hb)]
  rw [show p*D-G*P = (p-P)*D-(G-D)*P by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hv]
  have hw := mul_le_mul_of_nonneg_left (hv'.trans hd) he
  linarith only [mul_le_mul_of_nonneg_right hp hb.le,mul_le_mul_of_nonneg_right hq hv.le,
    mul_le_mul_of_nonneg_right hv' (mul_nonneg he hb.le),
    mul_le_mul_of_nonneg_right hw hh.le,mul_le_mul_of_nonneg_right hg (mul_nonneg he hb.le)]

namespace Site
variable (h : Site a i t)
include h

theorem speed_weight : |a.o.e t/|a.o.p t| - a.v i| ≤ 2*err a i*a.v i := by
  have hp := abs_pos.mpr h.nz
  have he := err_pos a i
  have hv := a.vpos i
  have hq : a.o.e t ≤ 2 * |a.o.p t|^2 := by
    rw [sq_abs]
    have hl := h.sq_j.trans (mul_le_mul_of_nonneg_right h.late h.wave.le)
    unfold Orbit.e at hl
    rw [Orbit.e]
    linarith only [hl,sq_nonneg (a.o.p t)]
  have hr := mul_le_mul_of_nonneg_left hq he.le
  have hb := mul_le_mul_of_nonneg_right h.cap hp.le
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  have ht : a.o.e t = |a.o.p t|^2+a.o.j t^2 := by rw [sq_abs]; rfl
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_right h.speed hp.le,
      sq_nonneg (a.o.j t),mul_pos (mul_pos he hv) hp]
  linarith only [ht,h.sq_j,hr,hb,mul_le_mul_of_nonneg_left hb he.le]

theorem denominator (hx : |x| ≤ 1) :
    a.H i/2 ≤ gate (a.o.h t) |a.o.p t| x ∧
    a.H i ≤ gate (a.H i) (a.v i) x ∧
    |gate (a.o.h t) |a.o.p t| x - gate (a.H i) (a.v i) x| ≤ 2*err a i*a.H i := by
  have hf := energy_change h.arc
  have hh := a.vlt i
  have hv := a.vpos i
  have hs := h.speed
  have hd := err_pos a i
  have he := mul_le_mul_of_nonneg_right h.late hv.le
  have hu := (abs_le.mp hx).2
  have hy := mul_le_mul_of_nonneg_right hu (abs_nonneg (a.o.p t))
  have hz := mul_le_mul_of_nonneg_right hu hv.le
  unfold gate
  refine ⟨by linarith only [hf,hh,he,hs,hy,(abs_le.mp (le_refl |a.o.h t-a.H i|)).1,h.cap,hv],
    by linarith only [hh,hz],?_⟩
  rw [show 2*a.o.h t-|a.o.p t| *x-(2*a.H i-a.v i*x) =
    2*(a.o.h t-a.H i)+(a.v i-|a.o.p t|)*x by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos two_pos,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.cap)]
  linarith only [hf,hs,mul_le_of_le_one_right (sub_nonneg.mpr h.cap) hx,
    mul_le_mul_of_nonneg_left hh.le hd.le]

theorem accuracy (hx : |x| ≤ 1) :
    |a.o.e t/|a.o.p t|/gate (a.o.h t) |a.o.p t| x-a.v i/gate (a.H i) (a.v i) x| ≤
      8*err a i := by
  obtain ⟨hl,hr,hq⟩ := h.denominator hx
  have hh := (a.vpos i).trans (a.vlt i)
  have hv := a.vpos i
  have hd := err_pos a i
  exact quotient_bound hv (a.vlt i).le hh hd.le hl hr h.speed_weight hq

end Site

end
end Tidal.Passage
