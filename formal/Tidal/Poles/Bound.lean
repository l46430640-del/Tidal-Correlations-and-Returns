import Tidal.Poles.Cross

open Set Filter Topology Real
namespace Tidal.Poles
noncomputable section
open Turn Tidal.Frame Tides Particle
open scoped Classical Matrix

/-! A stationary polar index at an incoming passage must be
close to the algebraically special value 1. No statistics enter. -/

variable {H n p R : ℝ}

theorem close (hp : 0 < p) (hn : 0 < n)
    (hc : p^2 < 4*n*(H-n)) (hd : defect H n p R = 0) :
    H^2 ≤ p^2+R^2 := by
  let b := (8*H+6*p)*n-p^2
  have hb : 0 < b := by
    dsimp [b]
    nlinarith only [hc,mul_pos hp hn,sq_nonneg n]
  have h : 0 ≤ b+(8*H*n-12*n^2-p^2) := by
    dsimp [b]
    nlinarith only [hc,mul_pos hp hn,sq_nonneg n]
  apply le_of_mul_le_mul_right _ hb
  change (H^2-p^2)*b+R^2*(8*H*n-12*n^2-p^2) = 0 at hd
  linarith only [hd,mul_nonneg (sq_nonneg R) h]

theorem qpos (hp : 0 < p) (hh : 0 < H) (R : ℝ) : 0 < q0 H p R := by
  unfold q0
  positivity

theorem dpos (hp : 0 < p) (hh : 0 < H) (hn : 0 < n) (R : ℝ) : 0 < d0 H n p R := by
  unfold d0
  positivity

theorem bound (hp : 0 < p) (hn : 0 < n) (hh : p < H)
    (he : H^2 ≤ p^2+R^2) :
    (1-Pencil.index (p^2*q0 H p R) (p^3*d0 H n p R))*p^2 ≤ 3*R^2 := by
  have hi := qpos hp (hp.trans hh) R
  have hj := dpos hp (hp.trans hh) hn R
  have hq : q0 H p R ≤ 12*(p^2+R^2) := by
    unfold q0
    nlinarith only [he,sq_nonneg (H-p),sq_nonneg R]
  have hd : 16*p^3 ≤ d0 H n p R := by
    unfold d0
    nlinarith only [mul_nonneg (sq_nonneg R) (show 0 ≤ 2*n+p by positivity),
      mul_le_mul_of_nonneg_left (show (2*p)^2 ≤ (H+p)^2 by gcongr; linarith) hp.le]
  let x := p^2/(p^2+R^2)
  have hx : 0 < x := by unfold x; positivity
  have he' : x^3 ≤ Pencil.index (p^2*q0 H p R) (p^3*d0 H n p R) := by
    unfold Pencil.index
    calc
      _ = 27*(p^3*(16*p^3))^2/(4*(p^2*(12*(p^2+R^2)))^3) := by
        dsimp [x]; field_simp; ring
      _ ≤ _ := by gcongr
  have hg : 3*x-2 ≤ x^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by positivity)]
  have hf : (1-(3*x-2))*p^2 ≤ 3*R^2 := by
    unfold x
    field_simp
    nlinarith only [sq_nonneg (R^2)]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hg.trans he') 1) (sq_nonneg p)).trans hf

variable {o : Orbit} {t : ℝ}

theorem strict (ht : o.a ≤ t) (hz : o.s t = 0) (hp : 0 < o.p t) :
    (S (pose o t 0)).re < 1 := by
  let m := pencil (polarInput (pose o t 0))
  obtain ⟨hi,hj⟩ := input (r := pose o t 0) (Rigidity.north _).2
  have he : S (pose o t 0) = (Pencil.index (I m) (J m) : ℝ) := by
    rw [S,hi,hj,Pencil.index,Pencil.index]
    push_cast
    rfl
  rw [he,Complex.ofReal_re,Pencil.index]
  have h : 0 < I m := positive ht 0
  let x := 3*J m/(2*I m)
  have hx : (residual m x).xb ≠ 0 := by
    have := o.rpos ht
    have := o.φpos ht
    simp only [residual,m,pencil,polarInput,pose,(Rigidity.vanish hz).1,hz,cosh_zero,
      mul_zero,zero_mul,zero_add,sub_zero,add_zero]
    rw [neg_mul,mul_neg,neg_ne_zero]
    positivity
  have hh : 0 < square (residual m x) := by
    unfold square
    positivity
  rw [complete (show m.xx+m.yy+m.bb = 0 from trace _)] at hh
  apply (div_lt_one (by positivity)).mpr
  unfold x at hh
  field_simp at hh
  linarith

theorem stationary (ht : o.a ≤ t) (hz : o.s t = 0) (hp : 0 < o.p t)
    (hv : Tides.velocity (pose o t 0) 0 = 0) :
    (1-(S (pose o t 0)).re)*o.amp t ≤ 3 := by
  obtain ⟨hi,hj,hd⟩ := at_zero ht hz
  have hr := o.rpos ht
  have hc : o.p t^2 < 4*o.n t*(o.h t-o.n t) := by
    rw [o.constraint ht,(Rigidity.vanish hz).2.2]
    exact lt_add_of_pos_right _ (o.φpos ht)
  have he : defect (o.h t) (o.n t) (o.p t) (o.R t) = 0 := by
    rw [hd,Complex.ofReal_eq_zero] at hv
    by_contra h
    have := qpos hp (o.hpos ht) (o.R t)
    have := dpos hp (o.hpos ht) (o.npos ht) (o.R t)
    exact (by positivity : 27*(o.p t^3*d0 (o.h t) (o.n t) (o.p t) (o.R t))*
      (-24*o.R t^2*o.p t^5*defect (o.h t) (o.n t) (o.p t) (o.R t))/
        (4*(o.p t^2*q0 (o.h t) (o.p t) (o.R t))^4) ≠ 0) hv
  have hu (x y : ℝ) : (Pencil.index (x:ℂ) y).re = Pencil.index x y := by
    rw [← Complex.ofReal_re (Pencil.index x y),Pencil.index,Pencil.index]; push_cast; rfl
  rw [S,hi,hj,hu,Orbit.amp,(Rigidity.vanish hz).2.2,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  exact bound hp (o.npos ht) (abs_lt.mp (o.p_lt ht)).2
    (close hp (o.npos ht) hc he)

end
end Tidal.Poles
