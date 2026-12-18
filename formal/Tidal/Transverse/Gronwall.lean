import Tidal.Transverse.Distance

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

def spanPart (a : Orbit) (t : ℝ) := 4*a.T t-ψ a t/2
def G (a b : Orbit) (L t : ℝ) :=
  (spanPart a t+spanPart b t)/L - L*log (S a t+S b t)

variable {a b : Orbit} {t u L : ℝ}

theorem dG (ha : a.a ≤ t) (hb : b.a ≤ t)
    (hra : a.R t ≤ a.n t) (hrb : b.R t ≤ b.n t) (hl : 0 < L) :
    ∃ v, HasDerivAt (G a b L) v t ∧
      K a t+K b t + w a b L t^2 ≤ w a b L t * v := by
  have hd (o : Orbit) (ht : o.a ≤ t) : HasDerivAt (spanPart o) (2*o.n t+o.h t) t := by
    convert ((o.dT ht).const_mul 4).sub ((dψ ht).div_const 2) using 1
    all_goals first | rfl | ring
  have hs := add_pos (spos ha) (spos hb)
  have hh : w a b L t ≤ (2*a.n t+a.h t+(2*b.n t+b.h t))/L := by
    apply div_le_div_of_nonneg_right _ hl.le
    unfold S
    linarith
  refine ⟨_,(((hd a ha).add (hd b hb)).div_const L).sub
    ((((dS ha).add (dS hb)).log hs.ne').const_mul L),?_⟩
  have he : w a b L t * (L*((-K a t + -K b t)/(S a t+S b t))) = -(K a t+K b t) := by
    unfold w
    field_simp
    ring
  simp only [Pi.add_apply]
  linarith only [he,mul_le_mul_of_nonneg_left hh (wpos ha hb hl).le]

theorem growth (ha : a.a ≤ u) (hb : b.a ≤ u) (hu : u ≤ t)
    (hr : ∀ x ∈ Icc u t, a.R x ≤ a.n x ∧ b.R x ≤ b.n x) (hl : 0 < L) :
    D a b L t ≤ D a b L u * exp (12*(G a b L t-G a b L u)) := by
  have h : D a b L t * exp (-(12*G a b L t)) ≤ D a b L u * exp (-(12*G a b L u)) := by
    apply decreases (f := fun y => D a b L y * exp (-(12*G a b L y))) hu
    intro x hx
    have hn := ha.trans hx.1
    have hn' := hb.trans hx.1
    obtain ⟨r,r'⟩ := hr x hx
    obtain ⟨c,hc,hc'⟩ := dD hn hn' r r' hl
    obtain ⟨d,hd,hd'⟩ := dG hn hn' r r' hl
    have hh : c ≤ 12*d*D a b L x := by
      apply le_of_mul_le_mul_left _ (wpos hn hn' hl)
      linarith only [hc', mul_le_mul_of_nonneg_right hd' (dpos a b L x)]
    refine ⟨_, hc.mul (hd.const_mul 12).neg.exp, ?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (-(12*G a b L x))).le]
  rw [exp_neg,exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [mul_sub,exp_sub,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact h

/-- The free initial component is log n. -/
structure Same (a b : Orbit) : Prop where
  startA : a.a = 0
  startB : b.a = 0
  area : a.R 0 = b.R 0
  position : a.s 0 = b.s 0
  momentum : a.p 0 = b.p 0
  twist : a.φ 0 = b.φ 0

def delta (a b : Orbit) := |log (a.n 0)-log (b.n 0)|

theorem Same.symm (h : Same a b) : Same b a :=
  ⟨h.startB,h.startA,h.area.symm,h.position.symm,h.momentum.symm,h.twist.symm⟩

theorem Same.areaTime (h : Same a b) : a.T 0 = b.T 0 := by simp [Orbit.T,h.area]

theorem delta_symm (a b : Orbit) : delta b a = delta a b := abs_sub_comm ..

theorem deltapos (a b : Orbit) : 0 ≤ delta a b := abs_nonneg _

theorem Same.initial (h : Same a b) (ha : a.h 0 ≤ 1) (hb : b.h 0 ≤ 1) (L : ℝ) :
    D a b L 0 ≤ 8*delta a b^2 := by
  have na := a.npos h.startA.le
  have nb := b.npos h.startB.le
  have hn := exp_diff (log (a.n 0)) (log (b.n 0))
  rw [exp_log na,exp_log nb] at hn
  change |a.n 0-b.n 0| ≤ (a.n 0+b.n 0)*delta a b at hn
  have ha' := a.n_lt h.startA.le
  have hb' := b.n_lt h.startB.le
  have hd := deltapos a b
  have h1 : |a.n 0-b.n 0| ≤ 2*delta a b :=
    hn.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have h2 : |a.h 0-b.h 0| ≤ 2*delta a b := by
    let c := (b.e 0+b.φ 0)/4
    have hc : 0 ≤ c := by
      have := b.φpos h.startB.le
      unfold c Orbit.e
      positivity
    have he : a.e 0 = b.e 0 := by simp [Orbit.e,Orbit.j,h.area,h.position,h.momentum]
    have aux (o : Orbit) (ho : o.a ≤ 0) (ho' : o.e 0+o.φ 0 = b.e 0+b.φ 0) :
        o.h 0 = o.n 0+c*exp (-log (o.n 0)) := by
      rw [exp_neg,exp_log (o.npos ho),← div_eq_mul_inv,← sub_eq_iff_eq_add',eq_div_iff (o.npos ho).ne']
      unfold c
      linarith only [o.constraint ho,ho']
    have ea := aux a h.startA.le (by rw [he,h.twist])
    have eb := aux b h.startB.le rfl
    have hu := exp_diff (-log (a.n 0)) (-log (b.n 0))
    rw [neg_sub_neg,abs_sub_comm (log (b.n 0))] at hu
    rw [ea,eb,add_sub_add_comm,← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hc]
    refine (add_le_add hn (mul_le_mul_of_nonneg_left hu hc)).trans ?_
    change _ + c*((_+_)*delta a b) ≤ _
    linarith only [mul_le_mul_of_nonneg_right
      (show a.n 0+b.n 0+c*(exp (-log (a.n 0))+exp (-log (b.n 0))) ≤ 2 by linarith) hd]
  simp only [D,U,V,ψ,h.areaTime,h.position,h.twist,h.momentum,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add,add_zero,mul_zero]
  linarith only [(sq_le_sq.mpr (h1.trans (le_abs_self _))),
    (sq_le_sq.mpr (h2.trans (le_abs_self _)))]

end
end Tidal.Transverse
