import Tidal.Passage.Scale

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}
open Rigidity

def cross (o : Orbit) (t : ℝ) :=
  (o.h t*o.e t-o.n t*o.j t^2)*o.p t+Rigidity.wall o t*o.j t*o.e t
def amp (o : Orbit) (t : ℝ) := o.h t*o.e t*√(o.e t)

namespace Site
variable (h : Site a i t)
include h

theorem even_error :
    |a₀ a.o t - (4*a.o.h t^2*a.o.e t-a.o.e t^2)| ≤
      12*err a i*a.o.e t*a.o.h t^2 := by
  have hn := a.o.npos h.active
  have he := h.wave
  have hh := a.o.hpos h.active
  have hv := err_pos a i
  have hl : Rigidity.wall a.o t^2*a.o.e t ≤ err a i*a.o.e t*a.o.h t^2 :=
    mul_le_mul h.sq_wall (a.o.e_lt h.active).le he.le (by positivity)
  have hb : a.o.j t^2*(a.o.n t*a.o.h t) ≤ err a i*a.o.e t*a.o.h t^2 := by
    rw [sq (a.o.h t)]
    exact mul_le_mul h.sq_j (mul_le_mul_of_nonneg_right (a.o.n_lt h.active).le hh.le)
      (by positivity) (by positivity)
  have hw := mul_le_mul h.jw (mul_le_mul (a.o.n_lt h.active).le (a.o.p_lt h.active).le
    (abs_nonneg _) hh.le) (by positivity : 0 ≤ a.o.n t*|a.o.p t|) (by positivity)
  let b := Rigidity.wall a.o t * a.o.j t * (a.o.n t*a.o.p t)
  have hy : |b| ≤ err a i*a.o.e t*a.o.h t^2 := by
    unfold b
    rw [abs_mul,abs_mul (a.o.n t),abs_of_pos hn,sq]
    exact hw
  rw [abs_le]
  unfold b at hy
  unfold a₀ evenPart
  constructor <;> linarith only [hl,hb,(abs_le.mp hy).1,(abs_le.mp hy).2,
    show 0 ≤ a.o.j t^2*(a.o.n t*a.o.h t) by positivity,
    show 0 ≤ Rigidity.wall a.o t^2*a.o.e t by positivity]

theorem odd_error :
    |abs (cross a.o t)-amp a.o t| ≤ 3*err a i*amp a.o t := by
  have hn := a.o.npos h.active
  have he := h.wave
  have hh := a.o.hpos h.active
  have hv := h.unit
  have hd := err_pos a i
  have h₁ := mul_le_mul h.sq_j (mul_le_mul (a.o.n_lt h.active).le h.p_le
    (abs_nonneg _) hh.le) (by positivity : 0 ≤ a.o.n t*|a.o.p t|) (by positivity)
  have h₂ := mul_le_mul h.jw (show a.o.e t ≤ a.o.h t*√(a.o.e t) by
    exact (sq_sqrt he.le).ge.trans (by rw [sq]; gcongr; exact h.wave_le)) he.le (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h.missing
    (show 0 ≤ a.o.h t*a.o.e t by positivity)
  let r := a.o.h t*a.o.e t*a.o.p t
  have hx : |cross a.o t - r| ≤ 2*err a i*amp a.o t := by
    rw [show cross a.o t-r = Rigidity.wall a.o t*a.o.j t*a.o.e t-a.o.j t^2*(a.o.n t*a.o.p t) by
      unfold cross r; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos he,abs_mul (a.o.j t^2),abs_of_nonneg (sq_nonneg (a.o.j t)),
      abs_mul (a.o.n t),abs_of_pos hn]
    unfold amp
    linarith only [h₁,h₂]
  have hy : |abs r-amp a.o t| ≤ err a i*amp a.o t := by
    unfold r amp
    rw [abs_mul,abs_of_pos (mul_pos hh he),abs_le]
    constructor
    · linarith only [h₃]
    have hm := mul_le_mul_of_nonneg_left h.p_le (mul_pos hh he).le
    exact (sub_nonpos.mpr hm).trans (by positivity)
  have hz := abs_sub_abs_le_abs_sub (cross a.o t) r
  have hz' := abs_sub_abs_le_abs_sub r (cross a.o t)
  rw [abs_sub_comm r] at hz'
  rw [abs_le] at hy ⊢
  constructor <;> linarith only [hz,hz',hx,hy.1,hy.2]

end Site

end
end Tidal.Passage
