import Tidal.Transverse.Gronwall

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! Window size u^10 around a return at T = u^8. The only
exponential loss has exponent O(u^6), uniformly from the initial
section up to that window. -/

def cost (u : ℝ) := exp (200*u^6)

structure Window (a : Orbit) (u : ℝ) : Prop where
  big : 10 ≤ u
  start : a.a = 0
  area : 0 ≤ a.T 0
  energy : a.h 0 ≤ 1
  small : ∀ x ≥ 0, a.R x ≤ a.n x
  normal : ∀ x ≥ 0, a.T x ≤ u^10 → exp (-u) ≤ a.n x
  twist : ∀ x ≥ 0, a.T x ≤ u^10 → |ψ a x| ≤ u^11

variable {a b : Orbit} {u x y : ℝ}

theorem cost_ge (hu : 10 ≤ u) : 10 ≤ cost u := by
  unfold cost
  have hp : 1 ≤ u := by linarith
  linarith only [one_le_pow₀ hp (n := 6),add_one_le_exp (200*u^6)]

theorem cost_aux (hu : 10 ≤ u) :
    10 * exp (72*u^6) * (u^5 * exp u) ≤ cost u ∧
    u^20 * exp u ≤ cost u := by
  have hup : 0 < u := by linarith
  have hv : u ≤ u^6 := le_self_pow₀ (by linarith) (by decide)
  have he : u ≤ exp u := by linarith [add_one_le_exp u]
  constructor
  · refine le_trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (hu.trans he) (exp_pos _).le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hup.le he 5) (exp_pos _).le)
      (by positivity) (by positivity)) ?_
    rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,cost,exp_le_exp]
    norm_num
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hup.le he 20)
      (exp_pos u).le) ?_
    rw [← exp_nat_mul,← exp_add,cost,exp_le_exp]
    norm_num
    linarith

theorem cost_pow (hu : 10 ≤ u) {k : ℕ} (hk : k ≤ 20) : u^k ≤ cost u := by
  have hp : 1 ≤ u := by linarith
  exact (pow_le_pow_right₀ hp hk).trans ((le_mul_of_one_le_right (by positivity)
    (one_le_exp (by linarith : 0 ≤ u))).trans (cost_aux hu).2)

namespace Window
variable (wa : Window a u) (wb : Window b u)

include wa in
theorem valid (hx : 0 ≤ x) : a.a ≤ x := wa.start.le.trans hx

include wa in
theorem h_le (hx : 0 ≤ x) : a.h x ≤ 1 := (a.h_le wa.start.le hx).trans wa.energy

include wa in
theorem span (hx : 0 ≤ x) (ht : a.T x ≤ u^10) :
    spanPart a x-spanPart a 0 ≤ 2*u^11 := by
  have ha := a.T_le wa.start.le hx
  have hb := abs_le.mp (wa.twist 0 le_rfl (ha.trans ht))
  have hc := abs_le.mp (wa.twist x hx ht)
  have hd : 4*u^10 ≤ u^11 := by
    rw [pow_succ u 10,mul_comm (u^10) u]
    exact mul_le_mul_of_nonneg_right (by linarith [wa.big]) (by positivity)
  unfold spanPart
  linarith only [hd,hb,hc,ht,wa.area]

include wa in
theorem S_le (hx : 0 ≤ x) : S a x ≤ 3 := by
  unfold S
  linarith [a.n_lt (wa.valid hx),wa.h_le hx,wa.small x hx]

include wa in
theorem S_ge (hx : 0 ≤ x) (ht : a.T x ≤ u^10) : exp (-u) ≤ S a x := by
  unfold S
  linarith only [wa.normal x hx ht,a.hpos (wa.valid hx),a.rpos (wa.valid hx)]

include wa in
theorem duration (hx : 0 ≤ x) (ht : a.T x ≤ u^10) : x ≤ cost u := by
  have he := deriv_compare (f := fun y => exp (-u)*y) (g := a.T) hx fun y hy =>
    ⟨_,_,(hasDerivAt_id' y).const_mul _,a.dT (wa.valid hy.1),by
      rw [mul_one]; exact wa.normal _ hy.1 ((a.T_le (wa.valid hy.1) hy.2).trans ht)⟩
  refine le_trans ?_ (cost_aux wa.big).2
  rw [← div_inv_eq_mul,le_div_iff₀ (by positivity)]
  rw [exp_neg] at he
  linarith only [he,ht,wa.area,pow_le_pow_right₀ (show 1 ≤ u by linarith [wa.big])
    (by decide : 10 ≤ 20)]

include wa wb in
theorem loss (hx : 0 ≤ x) (ht : a.T x ≤ u^10) (ht' : b.T x ≤ u^10) :
    G a b (u^5) x-G a b (u^5) 0 ≤ 6*u^6 := by
  have hp : 0 < u := by linarith [wa.big]
  have hi : log (S a 0+S b 0) ≤ u := by
    linarith only [wa.big,wa.S_le le_rfl,wb.S_le le_rfl,log_le_sub_one_of_pos
      (add_pos (spos wa.start.le) (spos wb.start.le))]
  have hj : -u ≤ log (S a x+S b x) := by
    rw [← exp_le_exp,exp_log (add_pos (spos (wa.valid hx)) (spos (wb.valid hx)))]
    exact (wa.S_ge hx ht).trans (le_add_of_nonneg_right (spos (wb.valid hx)).le)
  have hk : (spanPart a x+spanPart b x)/u^5-(spanPart a 0+spanPart b 0)/u^5 ≤ 4*u^6 := by
    rw [← sub_div,div_le_iff₀ (by positivity)]
    linarith only [wa.span hx ht,wb.span hx ht']
  unfold G
  linarith only [hk, mul_le_mul_of_nonneg_left (sub_le_sub hi hj) (by positivity : 0 ≤ u^5)]

include wa wb in
theorem local_estimate (h : Same a b) (hx : 0 ≤ x)
    (ht : a.T x ≤ u^10) (ht' : b.T x ≤ u^10) :
    X a b x ≤ cost u*delta a b ∧ Y a b x ≤ cost u*delta a b := by
  have hp : 1 ≤ u := by linarith [wa.big]
  have hd := deltapos a b
  have hg := growth h.startA.le h.startB.le hx
    (fun y hy => ⟨wa.small _ hy.1,wb.small _ hy.1⟩) (by positivity : 0 < u^5)
  have hf : exp (12*(G a b (u^5) x-G a b (u^5) 0)) ≤ exp (72*u^6) := by
    rw [exp_le_exp]; linarith only [loss wa wb hx ht ht']
  let N := 10 * exp (72*u^6)
  have hn : 3*D a b (u^5) x ≤ (N*delta a b)^2 := by
    have he := mul_le_mul (h.initial wa.energy wb.energy (u^5)) hf (exp_pos _).le (by positivity)
    have hj : exp (72*u^6) ≤ exp (72*u^6)^2 :=
      le_self_pow₀ (one_le_exp (by positivity)) (by decide)
    unfold N
    linarith only [hg,he,mul_le_mul_of_nonneg_left hj (sq_nonneg (delta a b)),
      mul_nonneg (sq_nonneg (delta a b)) (exp_pos (72*u^6)).le]
  have hn' : 0 ≤ N * delta a b := by unfold N; positivity
  have hm : N * (u^5 * exp u) ≤ cost u := (cost_aux wa.big).1
  have hc : N ≤ cost u := (le_mul_of_one_le_right (by unfold N; positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (one_le_exp (by linarith)))).trans hm
  obtain ⟨hb,hc',_⟩ := dist_bound a b (u^5) x
  refine ⟨(le_of_sq_le_sq (hb.trans hn) hn').trans (mul_le_mul_of_nonneg_right hc hd),?_⟩
  have hw : exp (-u) / u^5 * Y a b x ≤ N * delta a b := by
    refine le_trans ?_ (le_of_sq_le_sq (hc'.trans hn) hn')
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (by unfold Y; positivity)
    exact (wa.S_ge hx ht).trans (le_add_of_nonneg_right (spos (wb.valid hx)).le)
  rw [exp_neg,div_eq_mul_inv,← mul_inv,inv_mul_le_iff₀ (by positivity)] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hm hd]

/- It suffices to know the terminal time on one orbit. -/
include wa wb in
theorem close (h : Same a b) (hd : cost u*delta a b < 1) (hx : 0 ≤ x)
    (ht : a.T x+1 ≤ u^10) :
    b.T x ≤ u^10 ∧ X a b x ≤ cost u*delta a b ∧ Y a b x ≤ cost u*delta a b := by
  have ha : a.T x ≤ u^10 := by linarith
  suffices hb : b.T x ≤ u^10 from ⟨hb,wa.local_estimate wb h hx ha hb⟩
  by_contra! hh
  obtain ⟨y,hy,he⟩ := b.time_after wb.start.le (show b.T 0 ≤ u^10 by
    rw [← h.areaTime]; exact (a.T_le wa.start.le hx).trans ha)
  have hy' : y ≤ x := le_of_not_gt fun hy' => by
    linarith only [hh,he,b.T_strict (wb.valid hx) (wb.valid hy) hy']
  have hta := a.T_le (wa.valid hy) hy'
  have hz := (wa.local_estimate wb h hy (hta.trans ha) he.le).2
  unfold Y at hz
  linarith only [hz,hd,hta,ht,he,neg_le_abs (a.T y-b.T y),abs_nonneg (a.s y-b.s y),
    abs_nonneg (ψ a y-ψ b y)]

end Window

end
end Tidal.Transverse
