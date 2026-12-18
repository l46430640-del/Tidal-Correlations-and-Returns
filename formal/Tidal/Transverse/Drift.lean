import Tidal.Transverse.Increment

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! The two scalar drifts in fixed time. Each derivative contains
the weak wall exp(-2T) or exp(-2(T+sigma*s)) as a factor. -/

def P (a : Orbit) (σ x : ℝ) := σ*a.p x
def g (a : Orbit) (σ x : ℝ) := a.h x-P a σ x/2
def I (a : Orbit) (σ x : ℝ) :=
  (2*g a σ x-P a σ x)*a.e x - 2*a.n x*(a.e x-P a σ x^2)
def weak (a : Orbit) (σ x : ℝ) := exp (2*(-σ*a.s x-a.T x))
def rate (a : Orbit) (σ x : ℝ) := (area2 a x-weak a σ x)/4
def W (a : Orbit) (σ x : ℝ) := 4*(a.e x-2*a.n x*P a σ x)

variable {a : Orbit} {σ x t u : ℝ}

theorem dP (hx : a.a ≤ x) (hσ : σ = 1 ∨ σ = -1) :
    HasDerivAt (P a σ) (-a.j x^2-2*rate a σ x) x := by
  have hd : HasDerivAt a.p (force a x) x := (a.flow _ hx).hp
  obtain ⟨hs,hd',hr⟩ := wall_eq hx
  convert hd.const_mul σ using 1
  all_goals first | rfl | skip
  unfold rate
  rcases hσ with rfl|rfl
  · rw [show weak a 1 x = minus a x by simp [weak,minus]]
    linarith only [hd',hs,hr]
  · rw [show weak a (-1) x = plus a x by simp [weak,plus]]
    linarith only [hd',hs,hr]

theorem dg (hx : a.a ≤ x) (hσ : σ = 1 ∨ σ = -1) :
    HasDerivAt (g a σ) (rate a σ x) x := by
  convert (a.dh hx).sub ((dP hx hσ).div_const 2) using 1
  all_goals first | rfl | ring

theorem dI (hx : a.a ≤ x) (hσ : σ = 1 ∨ σ = -1) :
    HasDerivAt (I a σ) (W a σ x*rate a σ x) x := by
  have hp := dP hx hσ
  have he := a.de hx
  have hj : a.e x-P a σ x^2 = a.j x^2 := by
    rcases hσ with rfl|rfl <;> simp [Orbit.e,P]
  convert ((((dg hx hσ).const_mul 2).sub hp).mul he).sub
    (((a.flow x hx).hn.const_mul 2).mul (he.sub (hp.pow 2))) using 1
  all_goals first | rfl | skip
  norm_num [W,g]
  linarith only [congrArg (fun y => a.j x^2*y) (a.constraint hx),
    congrArg (fun y => y*a.φ x) hj,congrArg (fun y => y*a.j x^2) hj]

variable {A B : Train} {i : ℕ}

theorem Strand.self (p : Strand A i u t σ) : Pair A A i u t σ := by
  have he : delta A.o A.o = 0 := by simp [delta]
  have hh (j : ℕ) (hj : A.T j ≤ u^10) : Match A A j u := by
    exact ⟨by simp [he],hj,hj,by simp [he],by simp [he]⟩
  exact ⟨p,p,⟨p.start,p.start,rfl,rfl,rfl,rfl⟩,⟨cost_ge p.big,deltapos ..,by simp [he]⟩,
    hh _ ((A.time_mono (Nat.lt_succ_self i)).le.trans p.cap),hh _ p.cap⟩

theorem Pair.control (p : Pair A B i u t σ)
    (ha : x ∈ Icc (A.z i) (A.z (i+1))) (hb : x ∈ Icc (B.z i) (B.z (i+1))) :
    X A.o B.o x ≤ cost u*delta A.o B.o ∧ Y A.o B.o x ≤ cost u*delta A.o B.o :=
  p.left.toWindow.local_estimate p.right.toWindow p.same (p.left.point ha).1
    (p.left.point ha).2.2.1 (p.right.point hb).2.2.1

theorem Strand.weak (p : Strand A i u t σ) (hx : x ∈ Icc (A.z i) (A.z (i+1))) :
    area2 A.o x ≤ exp (-(2*t)) ∧ Transverse.weak A.o σ x ≤ exp (-(2*t)) := by
  obtain ⟨_,ht,_,hs⟩ := p.point hx
  unfold area2 Transverse.weak
  constructor <;> rw [exp_le_exp] <;> linarith

theorem Pair.rate_fit (p : Pair A B i u t σ)
    (ha : x ∈ Icc (A.z i) (A.z (i+1))) (hb : x ∈ Icc (B.z i) (B.z (i+1))) :
    Fit (cost u) (delta A.o B.o) 2 (exp (-(2*t))) (rate A.o σ x) (rate B.o σ x) := by
  have hm := p.tiny.big
  have hd := p.tiny.pos
  have hy := (p.control ha hb).2
  have hu : 1 ≤ cost u := by linarith
  have he := exp_pos (-(2*t))
  obtain ⟨a1,a2⟩ := p.left.weak ha
  obtain ⟨b1,b2⟩ := p.right.weak hb
  have bound (o : Orbit) (h1 : area2 o x ≤ exp (-(2*t))) (h2 : weak o σ x ≤ exp (-(2*t))) :
      |rate o σ x| ≤ cost u^2*exp (-(2*t)) := by
    unfold rate
    rw [abs_le]
    constructor <;> linarith only [h1,h2,show 0 < area2 o x from exp_pos _,
      show 0 < weak o σ x from exp_pos _,he,
      le_mul_of_one_le_left he.le (one_le_pow₀ hu (n := 2))]
  refine ⟨hm,hd,he.le,bound _ a1 a2,bound _ b1 b2,?_⟩
  have aux (y z : ℝ) (h1 : exp y ≤ exp (-(2*t))) (h2 : exp z ≤ exp (-(2*t)))
      (h3 : |y-z| ≤ 2*Y A.o B.o x) :
      |exp y-exp z| ≤ 2*exp (-(2*t))*(2*(cost u*delta A.o B.o)) :=
    (exp_diff y z).trans (mul_le_mul (by linarith) (h3.trans (by linarith)) (abs_nonneg _)
      (by positivity))
  have abs1 : |area2 A.o x-area2 B.o x| ≤ _ := aux _ _ a1 b1 (by
    unfold Y
    rw [abs_le]
    constructor <;> linarith only [le_abs_self (A.o.T x-B.o.T x),neg_le_abs (A.o.T x-B.o.T x),
      abs_nonneg (A.o.s x-B.o.s x),abs_nonneg (ψ A.o x-ψ B.o x)])
  have abs2 : |weak A.o σ x-weak B.o σ x| ≤ _ := aux _ _ a2 b2 (by
    unfold Y
    rw [abs_le]
    rcases p.left.orient with rfl|rfl <;> constructor <;>
      linarith only [le_abs_self (A.o.T x-B.o.T x),neg_le_abs (A.o.T x-B.o.T x),
        le_abs_self (A.o.s x-B.o.s x),neg_le_abs (A.o.s x-B.o.s x),abs_nonneg (ψ A.o x-ψ B.o x)])
  unfold rate
  rw [abs_le] at abs1 abs2 ⊢
  constructor <;> linarith only [abs1,abs2,mul_le_mul_of_nonneg_right
    (show 2 ≤ cost u by linarith) (by positivity : 0 ≤ cost u*exp (-(2*t))*delta A.o B.o)]

theorem Window.unit {o : Orbit} (q : Window o u) (hx : 0 ≤ x) (hσ : σ = 1 ∨ σ = -1) :
    |o.n x| ≤ 1 ∧ |o.h x| ≤ 1 ∧ |P o σ x| ≤ 1 ∧ |o.φ x| ≤ 1 := by
  have hv := q.valid hx
  have hh := q.h_le hx
  rw [abs_of_pos (o.npos hv),abs_of_pos (o.hpos hv),P,abs_mul,abs_of_pos (o.φpos hv)]
  rw [show |σ| = 1 by rcases hσ with rfl|rfl <;> norm_num,one_mul]
  refine ⟨(o.n_lt hv).le.trans hh,hh,(o.p_lt hv).le.trans hh,?_⟩
  have hc := o.constraint hv
  unfold Orbit.e at hc
  linarith only [hc,sq_nonneg (o.p x),sq_nonneg (o.j x),sq_nonneg (o.h x-2*o.n x),
    pow_le_pow_left₀ (o.hpos hv).le hh 2]

theorem Pair.W_fit (p : Pair A B i u t σ)
    (ha : x ∈ Icc (A.z i) (A.z (i+1))) (hb : x ∈ Icc (B.z i) (B.z (i+1))) :
    Fit (cost u) (delta A.o B.o) 18 1 (W A.o σ x) (W B.o σ x) := by
  have hm := p.tiny.big
  have hd := p.tiny.pos
  have hax := (p.left.point ha).1
  have hbx := (p.right.point hb).1
  have hA := p.left.valid hax
  have hB := p.right.valid hbx
  obtain ⟨a1,a2,a3,a4⟩ := p.left.toWindow.unit hax p.left.orient
  obtain ⟨b1,b2,b3,b4⟩ := p.right.toWindow.unit hbx p.right.orient
  obtain ⟨hx,hy⟩ := p.control ha hb
  have hn := Fit.unit (k := 1) hm hd a1 b1 (by
    rw [pow_one]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hx))
  have hh := Fit.unit (k := 1) hm hd a2 b2 (by
    rw [pow_one]
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hx)
  have hp := Fit.unit (k := 1) hm hd a3 b3 (by
    rw [pow_one,P,P,← mul_sub,abs_mul,show |σ| = 1 by rcases p.left.orient with rfl|rfl <;> norm_num,
      one_mul]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hx))
  have hφ := Fit.unit (k := 2) hm hd a4 b4 (by
    have h := exp_diff (ψ A.o x) (ψ B.o x)
    rw [show exp (ψ A.o x) = A.o.φ x from exp_log (A.o.φpos hA),
      show exp (ψ B.o x) = B.o.φ x from exp_log (B.o.φpos hB)] at h
    have hu : |ψ A.o x-ψ B.o x| ≤ cost u*delta A.o B.o :=
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hy
    refine h.trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul (by linarith [le_abs_self (A.o.φ x),le_abs_self (B.o.φ x)]) hu
      (abs_nonneg _) (by linarith))
  have h2 := Fit.const hm hd (x := 2) (by norm_num)
  have h4 := Fit.const hm hd (x := 4) (by norm_num)
  have he := (((h4.times hn).times (hh.sub hn)).sub hφ)
  rw [A.o.constraint hA,B.o.constraint hB,add_sub_cancel_right,add_sub_cancel_right] at he
  exact h4.times (he.sub ((h2.times hn).times hp))

theorem Pair.I_fit (p : Pair A B i u t σ)
    (ha : x ∈ Icc (A.z i) (A.z (i+1))) (hb : x ∈ Icc (B.z i) (B.z (i+1))) :
    Fit (cost u) (delta A.o B.o) 21 (exp (-(2*t)))
      (W A.o σ x*rate A.o σ x) (W B.o σ x*rate B.o σ x) :=
  (p.W_fit ha hb).scaleBy (p.rate_fit ha hb)

def lift (A : Train) (i : ℕ) := A.H (i+1)-A.H i+(A.v i+A.v (i+1))/2
def G₀ (A : Train) (i : ℕ) := 2*A.H i-A.v i
def changeI (A : Train) (i : ℕ) :=
  (G₀ A i+2*lift A i+A.v (i+1))*A.v (i+1)^2 - (G₀ A i-A.v i)*A.v i^2

theorem Strand.g_eq (q : Strand A i u t σ) :
    g A.o σ (A.z (i+1))-g A.o σ (A.z i) = lift A i := by
  unfold g P lift Train.H
  rw [q.forward,q.reverse]
  ring

theorem Strand.I_eq (q : Strand A i u t σ) :
    I A.o σ (A.z (i+1))-I A.o σ (A.z i) = changeI A i := by
  have he (j : ℕ) : A.o.e (A.z j) = A.v j^2 := by
    simp [Orbit.e,Orbit.j,(A.chain j).left,Train.v]
  unfold I g P changeI G₀ lift Train.H
  rw [he,he,q.forward,q.reverse]
  ring

theorem Pair.lift_fit (p : Pair A B i u t σ) :
    Fit (cost u) (delta A.o B.o) 6 (exp (-(2*t))) (lift A i) (lift B i) := by
  have aux (D : Train) (q : Strand D i u t σ) :
      Rate (g D.o σ) (D.z i) (D.z (i+1)) (cost u^2*exp (-(2*t))) := fun _ hx =>
    ⟨_,dg (q.valid (q.point hx).1) q.orient,(q.self.rate_fit hx hx).left⟩
  rw [← p.left.g_eq,← p.right.g_eq]
  exact p.increments (exp_pos _).le (aux _ p.left) (aux _ p.right) fun _ ha hb =>
    ⟨_,_,dg (p.left.valid (p.left.point ha).1) p.left.orient,
      dg (p.right.valid (p.right.point hb).1) p.right.orient,p.rate_fit ha hb⟩

theorem Pair.change_fit (p : Pair A B i u t σ) :
    Fit (cost u) (delta A.o B.o) 25 (exp (-(2*t))) (changeI A i) (changeI B i) := by
  have aux (D : Train) (q : Strand D i u t σ) :
      Rate (I D.o σ) (D.z i) (D.z (i+1)) (cost u^21*exp (-(2*t))) := fun _ hx =>
    ⟨_,dI (q.valid (q.point hx).1) q.orient,(q.self.I_fit hx hx).left⟩
  rw [← p.left.I_eq,← p.right.I_eq]
  exact p.increments (exp_pos _).le (aux _ p.left) (aux _ p.right) fun _ ha hb =>
    ⟨_,_,dI (p.left.valid (p.left.point ha).1) p.left.orient,
      dI (p.right.valid (p.right.point hb).1) p.right.orient,p.I_fit ha hb⟩

end
end Tidal.Transverse
