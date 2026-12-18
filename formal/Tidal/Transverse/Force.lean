import Tidal.Phase.Train
import Tidal.Phase.Comparison

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! A two-trajectory estimate in lambda time. Keep H as a third
velocity. Then every force is a linear combination of exponentials
of the three positions, and one decreasing function pays for all of them. -/

def ψ (o : Orbit) (t : ℝ) := log (o.φ t)
def S (o : Orbit) (t : ℝ) := o.h t + o.n t + o.R t
def K (o : Orbit) (t : ℝ) := o.j t^2/2 + o.φ t/2 + o.n t*o.R t
def force (o : Orbit) (t : ℝ) := -o.R t^2 * sinh (o.s t)*cosh (o.s t)

variable {a b : Orbit} {t u : ℝ}

theorem dψ (ht : a.a ≤ t) : HasDerivAt (ψ a) (4*a.n t-2*a.h t) t := by
  have hd := (a.flow t ht).hφ.log (a.φpos ht).ne'
  rwa [mul_div_cancel_right₀ _ (a.φpos ht).ne'] at hd

theorem dS (ht : a.a ≤ t) : HasDerivAt (S a) (-K a t) t := by
  have q := a.flow t ht
  convert ((a.dh ht).add q.hn).add q.hR using 1
  all_goals first | rfl | (unfold K; ring)

theorem spos (ht : a.a ≤ t) : 0 < S a t :=
  add_pos (add_pos (a.hpos ht) (a.npos ht)) (a.rpos ht)

theorem kpos (ht : a.a ≤ t) : 0 < K a t := by
  have := a.npos ht
  have := a.φpos ht
  have := a.rpos ht
  unfold K
  positivity

theorem exp_diff (x y : ℝ) : |exp x-exp y| ≤ (exp x+exp y)*|x-y| := by
  have h (a b : ℝ) : exp a - exp b ≤ (exp a+exp b)*|a-b| := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add, add_sub_cancel] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (exp_pos a).le,
      mul_nonneg (exp_pos b).le (abs_nonneg (a-b))]
  rw [abs_sub_le_iff]
  exact ⟨h _ _,by rw [add_comm,abs_sub_comm]; exact h _ _⟩

def plus (o : Orbit) (t : ℝ) := exp (2*(o.s t-o.T t))
def minus (o : Orbit) (t : ℝ) := exp (2*(-o.s t-o.T t))
def area2 (o : Orbit) (t : ℝ) := exp (2*(-o.T t))

theorem wall_eq (ht : a.a ≤ t) :
    plus a t + minus a t = 2*a.R t^2 + 4*a.j t^2 ∧
    minus a t - plus a t = 4 * force a t ∧ area2 a t = a.R t^2 := by
  have h (x : ℝ) : exp (2*(x-a.T t)) = (exp x*a.R t)^2 := by
    rw [two_mul,exp_add,sub_eq_add_neg,exp_add,a.area_eq ht,sq]
  have hh : exp (a.s t) * exp (-a.s t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [plus,minus,area2,h,h,two_mul (-a.T t),exp_add,a.area_eq ht,Orbit.j,force,sinh_eq,cosh_eq]
  refine ⟨?_, by ring, by ring⟩
  linarith only [congrArg (fun z => a.R t^2*z) hh]

theorem wall_bound (ht : a.a ≤ t) (hr : a.R t ≤ a.n t) :
    plus a t + minus a t ≤ 8*K a t ∧ area2 a t ≤ K a t ∧ a.φ t ≤ 2*K a t := by
  rw [(wall_eq ht).1,(wall_eq ht).2.2]
  unfold K
  refine ⟨?_,?_,?_⟩ <;> linarith only [mul_le_mul_of_nonneg_right hr (a.rpos ht).le,
    sq_nonneg (a.j t),sq_nonneg (a.R t),a.φpos ht]

def X (a b : Orbit) (t : ℝ) :=
  |a.p t-b.p t| + |a.n t-b.n t| + |a.h t-b.h t|
def Y (a b : Orbit) (t : ℝ) :=
  |a.T t-b.T t| + |a.s t-b.s t| + |ψ a t-ψ b t|

theorem force_bound (ha : a.a ≤ t) (hb : b.a ≤ t)
    (hra : a.R t ≤ a.n t) (hrb : b.R t ≤ b.n t) :
    |force a t-force b t| ≤ 4*(K a t+K b t)*Y a b t ∧
    |-a.φ t/2-(-b.φ t/2)| ≤ 4*(K a t+K b t)*Y a b t ∧
    |-a.j t^2/2-(-b.j t^2/2)| ≤ 4*(K a t+K b t)*Y a b t := by
  have hy : 0 ≤ Y a b t := by unfold Y; positivity
  obtain ⟨pa,qa,ra⟩ := wall_bound ha hra
  obtain ⟨pb,qb,rb⟩ := wall_bound hb hrb
  have h1 : |plus a t-plus b t| ≤ (plus a t+plus b t)*(2*Y a b t) := by
    apply (exp_diff ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    unfold Y
    constructor <;> linarith only [le_abs_self (a.s t-b.s t),neg_le_abs (a.s t-b.s t),
      le_abs_self (a.T t-b.T t),neg_le_abs (a.T t-b.T t),abs_nonneg (ψ a t-ψ b t)]
  have h2 : |minus a t-minus b t| ≤ (minus a t+minus b t)*(2*Y a b t) := by
    apply (exp_diff ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    unfold Y
    constructor <;> linarith only [le_abs_self (a.s t-b.s t),neg_le_abs (a.s t-b.s t),
      le_abs_self (a.T t-b.T t),neg_le_abs (a.T t-b.T t),abs_nonneg (ψ a t-ψ b t)]
  have h3 : |area2 a t-area2 b t| ≤ (area2 a t+area2 b t)*(2*Y a b t) := by
    apply (exp_diff ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    unfold Y
    constructor <;> linarith only [le_abs_self (a.T t-b.T t),neg_le_abs (a.T t-b.T t),
      abs_nonneg (a.s t-b.s t),abs_nonneg (ψ a t-ψ b t)]
  have h4 : |a.φ t-b.φ t| ≤ (a.φ t+b.φ t)*Y a b t := by
    have hx := exp_diff (ψ a t) (ψ b t)
    rw [show exp (ψ a t) = a.φ t from exp_log (a.φpos ha),
      show exp (ψ b t) = b.φ t from exp_log (b.φpos hb)] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _))) (add_pos (a.φpos ha) (b.φpos hb)).le)
  obtain ⟨ea,fa,ga⟩ := wall_eq ha
  obtain ⟨eb,fb,gb⟩ := wall_eq hb
  rw [abs_le] at h1 h2 h3 h4
  have h5 := mul_le_mul_of_nonneg_right (add_le_add pa pb) hy
  have h6 := mul_le_mul_of_nonneg_right (add_le_add qa qb) hy
  have h7 := mul_nonneg (add_pos (kpos ha) (kpos hb)).le hy
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor
  · linarith only [h1,h2,fa,fb,h5]
  · linarith only [h1,h2,fa,fb,h5]
  · linarith only [h4,mul_le_mul_of_nonneg_right (add_le_add ra rb) hy,h7]
  · linarith only [h4,mul_le_mul_of_nonneg_right (add_le_add ra rb) hy,h7]
  · linarith only [h1,h2,h3,ea,eb,ga,gb,h5,h6,h7]
  · linarith only [h1,h2,h3,ea,eb,ga,gb,h5,h6,h7]

end
end Tidal.Transverse
