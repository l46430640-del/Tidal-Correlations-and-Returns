import Tidal.Transverse.Polynomial

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! The two sides of the energy minimum are global monotonicity
sheets. Secants suffice on either sheet, including across gaps. -/

variable {n m H J v r s a b T σ : ℝ}

theorem log_secant (hn : 0 < n) (hm : 0 < m) (ha : 1 ≤ n*T^2) (hb : 1 ≤ m*T^2) :
    |log n-log m| ≤ T^2*|n-m| := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1 ≤ y*T^2) :
      log x-log y ≤ T^2*|x-y| := by
    rw [← log_div hx.ne' hy.ne']
    apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    linarith only [le_abs_self (x-y),mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]
  rw [abs_sub_le_iff]
  exact ⟨aux _ _ hn hm hb,by rw [abs_sub_comm]; exact aux _ _ hm hn ha⟩

theorem secant (hn : 0 < n) (hm : 0 < m) (hn' : n < H) (hm' : m < J)
    (hh : H ≤ 1) (hj : J ≤ 1) (hc : n*(H-n) = m*(J-m))
    (ha : 1 ≤ n*T^2) (hb : 1 ≤ m*T^2)
    (hs : σ = 1 ∨ σ = -1) (hx : 1 ≤ T^2*(σ*(2*n-H))) (hy : 1 ≤ T^2*(σ*(2*m-J))) :
    |log n-log m| ≤ T^4*|H-J| ∧ |H-J| ≤ 2*|log n-log m| := by
  have he : (n+m)*|H-J| = |(2*n-H)+(2*m-J)| * |n-m| := by
    rw [← abs_of_pos (add_pos hn hm),← abs_mul,← abs_mul]
    congr 1
    linarith only [hc]
  have hu : 2 ≤ T^2*|(2*n-H)+(2*m-J)| := by
    rcases hs with rfl|rfl
    · linarith only [hx,hy,mul_le_mul_of_nonneg_left (le_abs_self ((2*n-H)+(2*m-J))) (sq_nonneg T)]
    · linarith only [hx,hy,mul_le_mul_of_nonneg_left (neg_le_abs ((2*n-H)+(2*m-J))) (sq_nonneg T)]
  have hl : |n-m| ≤ T^2 * |H-J| := by
    linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (n-m)),congrArg (fun x => T^2*x) he,
      mul_le_mul_of_nonneg_right (show n+m ≤ 2 by linarith)
        (mul_nonneg (sq_nonneg T) (abs_nonneg (H-J)))]
  have hv : |(2*n-H)+(2*m-J)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hd := exp_diff (log n) (log m)
  rw [exp_log hn,exp_log hm] at hd
  constructor
  · linarith only [log_secant hn hm ha hb,mul_le_mul_of_nonneg_left hl (sq_nonneg T)]
  · apply le_of_mul_le_mul_left _ (add_pos hn hm)
    linarith only [he,hd,mul_le_mul_of_nonneg_right hv (abs_nonneg (n-m))]

theorem radial_secant (hv : 0 < v) (ha : r ∈ Ioo (0:ℝ) 1)
    (hb : s ∈ Ioo (0:ℝ) 1) (hh : H ≤ 1) (hj : J ≤ 1)
    (hr : 2*H*r = v*(1+r^2)) (hs : 2*J*s = v*(1+s^2))
    (ht : 1 ≤ v*T^2) (hg : 1 ≤ (1-r)*T) :
    |H-J| ≤ 2*T^2*|r-s| ∧ |r-s| ≤ 2*T^3*|H-J| := by
  have hp := ha.1
  have hq := hb.1
  have ht' : 0 < T := pos_of_mul_pos_right (zero_lt_one.trans_le hg) (sub_nonneg.mpr ha.2.le)
  have hk : 0 < 1-r*s := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left hp.le ha.2 hb.2.le)
  have he : 2*r*s*|H-J| = v*|r-s| * (1-r*s) := by
    rw [← abs_of_pos (by positivity : 0 < 2*r*s),← abs_mul,
      show 2*r*s*(H-J) = v*(s-r)*(1-r*s) by
        linarith only [congrArg (fun z => z*s) hr,congrArg (fun z => z*r) hs],
      abs_mul,abs_mul,abs_of_pos hv,abs_of_pos hk,abs_sub_comm]
  have h1 : v ≤ 2*r := by
    linarith only [hr,mul_nonneg hv.le (sq_nonneg r),mul_le_mul_of_nonneg_right hh hp.le]
  have h2 : v ≤ 2*s := by
    linarith only [hs,mul_nonneg hv.le (sq_nonneg s),mul_le_mul_of_nonneg_right hj hq.le]
  constructor
  · have hu : v*|H-J| ≤ 2*|r-s| := by
      apply le_of_mul_le_mul_left _ hv
      linarith only [he,mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hv.le (by positivity))
        (abs_nonneg (H-J)),show 0 ≤ v*|r-s| * r*s by positivity]
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (H-J)),
      mul_le_mul_of_nonneg_left hu (sq_nonneg T)]
  · have hg' : 1 ≤ T*(1-r*s) := by
      rw [mul_comm]
      exact hg.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
        (mul_le_of_le_one_right hp.le hb.2.le) _) ht'.le)
    have h3 : r*s ≤ 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ht hg')
      (abs_nonneg (r-s)),congrArg (fun z => T^3*z) he,
        mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ T^3*|H-J|)]

structure Sheet (A : Train) (C σ : ℝ) : Prop extends Polynomial A C where
  sign : σ = 1 ∨ σ = -1
  side : 1 ≤ A.T 0^2*(σ*(2*A.o.n 0-A.H 0))

variable {A B : Train} {C α : ℝ}

theorem initial_bounds (p : Sheet A C σ) (q : Sheet B C σ) (h : Same A.o B.o)
    (ha : A.Late C α) (hb : B.Late C α) :
    delta A.o B.o ≤ 2*A.T 0^6*|A.r 0-B.r 0| ∧
    |A.r 0-B.r 0| ≤ 4*A.T 0^3*delta A.o B.o := by
  have he : A.T 0 = B.T 0 := by rw [Train.T,Train.T,p.zero,q.zero,h.areaTime]
  have hv : A.v 0 = B.v 0 := by rw [Train.v,Train.v,p.zero,q.zero,h.momentum]
  have ea : A.o.h 0 = A.H 0 := by rw [Train.H,p.zero]
  have eb : B.o.h 0 = B.H 0 := by rw [Train.H,q.zero]
  have hh : A.o.n 0*(A.H 0-A.o.n 0) = B.o.n 0*(B.H 0-B.o.n 0) := by
    have hc := A.o.constraint p.start.le
    have hc' := B.o.constraint q.start.le
    have hu : A.o.e 0 = B.o.e 0 := by
      simp [Orbit.e,Orbit.j,h.area,h.position,h.momentum]
    rw [ea,hu,h.twist] at hc
    rw [eb] at hc'
    linarith only [hc,hc']
  have hg : 1 ≤ A.o.n 0*A.T 0^2 := by
    rw [Train.T,p.zero]; exact (p.positive ha le_rfl).2
  have hg' : 1 ≤ B.o.n 0*A.T 0^2 := by
    rw [he,Train.T,q.zero]; exact (q.positive hb le_rfl).2
  have hp : 0 < A.T 0 := by linarith [(ha.sizes 0).1]
  obtain ⟨h1,h2⟩ := secant (A.o.npos p.start.le) (B.o.npos q.start.le)
    ((A.o.n_lt p.start.le).trans_eq ea) ((B.o.n_lt q.start.le).trans_eq eb)
    (ha.h_le 0) (hb.h_le 0) hh hg hg' p.sign p.side (by rw [he]; exact q.side)
  have hs : 2*B.H 0*B.r 0 = A.v 0*(1+B.r 0^2) := by
    rw [hv]; exact (phase_eq (B.vpos 0) (B.vlt 0)).2.2
  obtain ⟨h3,h4⟩ := radial_secant (A.vpos 0) (A.observed 0) (B.observed 0)
    (ha.h_le 0) (hb.h_le 0) (phase_eq (A.vpos 0) (A.vlt 0)).2.2 hs (p.speed 0) (p.gap 0)
  unfold delta
  exact ⟨by linarith only [h1,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A.T 0^4)],
    by linarith only [h4,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ A.T 0^3)]⟩

theorem bilip (p : Sheet A C σ) (q : Sheet B C σ) (h : Same A.o B.o)
    (ha : Strong A C α 1) (hb : Strong B C α 1) (ht : 4*A.T 0^6 < exp (A.T 0)) :
    delta A.o B.o ≤ 4*A.T 0^6*|phase A.r 0-phase B.r 0| ∧
    |phase A.r 0-phase B.r 0| ≤ (4*A.T 0^3+1)*delta A.o B.o := by
  obtain ⟨hl,hu⟩ := initial_bounds p q h ha.toLate hb.toLate
  have hc := ha.lipschitz hb h
  rw [one_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)] at hc
  have he : 1 ≤ exp (A.T 0) := one_le_exp (by linarith [(ha.sizes 0).1])
  let d := (phase A.r 0-A.r 0)-(phase B.r 0-B.r 0)
  have h1 : 4*A.T 0^6*|d| ≤ delta A.o B.o := by
    linarith only [hc,mul_le_mul_of_nonneg_right ht.le (abs_nonneg d)]
  have h2 : |d| ≤ delta A.o B.o := by
    linarith only [hc,mul_le_mul_of_nonneg_right he (abs_nonneg d)]
  have h3 : |A.r 0-B.r 0| ≤ |phase A.r 0-phase B.r 0| + |d| := by
    rw [show A.r 0-B.r 0 = phase A.r 0-phase B.r 0 - d by unfold d; ring]
    exact abs_sub ..
  constructor
  · linarith only [hl,h1,mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A.T 0^6)]
  · rw [show phase A.r 0-phase B.r 0 = A.r 0-B.r 0+d by unfold d; ring]
    linarith only [hu,h2,abs_add_le (A.r 0-B.r 0) d]

end
end Tidal.Transverse
