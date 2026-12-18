import Tidal.Transverse.Comparison

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! An explicit polynomial criterion, weaker than the exclusions
obtained from volume estimates. No initial data derivatives appear. -/

structure Polynomial (A : Train) (C : ℝ) : Prop extends A.Good C where
  start : A.o.a = 0
  zero : A.z 0 = 0
  density : ∀ x ≥ 0, 1 ≤ (A.o.n x)^10*(A.o.T x)^11
  twist : ∀ x ≥ 0, (ψ A.o x)^10 ≤ (A.o.T x)^11
  separated : ∀ i, 1 ≤ A.T i*|A.r i-1/2|

variable {A B : Train} {C α β u x : ℝ}

theorem threshold (C : ℝ) (hab : β < α) :
    ∀ᶠ L : ℝ in atTop, ∀ u ≥ 0, L ≤ u^8 →
      10 ≤ u ∧ 6*C ≤ u ∧ 100000 ≤ (α-β)*u^2 ∧ u^20 ≤ exp u := by
  have hp := sub_pos.mpr hab
  obtain ⟨B,hB⟩ := eventually_atTop.1 (dominates (show (0:ℝ)<1 by norm_num) 20 1)
  let v := max (max 10 (6*C)) (max (100000/(α-β)) B)
  filter_upwards [eventually_ge_atTop (v^8)] with L hl u hu ht
  have h1 : v ≤ u := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hu (hl.trans ht)
  obtain ⟨ha,hb⟩ := max_le_iff.mp h1
  obtain ⟨hc,hd⟩ := max_le_iff.mp ha
  obtain ⟨he,hf⟩ := max_le_iff.mp hb
  refine ⟨hc,hd,?_,by simpa using (hB u hf).le⟩
  rw [← div_le_iff₀' hp]
  exact he.trans (le_self_pow₀ (by linarith) (by decide))

theorem Polynomial.positive (p : Polynomial A C) (ha : A.Late C α) (hx : 0 ≤ x) :
    1 ≤ A.o.T x ∧ 1 ≤ A.o.n x*A.o.T x^2 := by
  have ht : 1 ≤ A.o.T x := by
    apply le_trans _ (A.o.T_le p.start.le hx)
    have hh := (ha.sizes 0).1
    rw [Train.T,p.zero] at hh
    linarith
  refine ⟨ht,?_⟩
  have hn := A.o.npos (p.start.le.trans hx)
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  rw [one_pow,mul_pow,← pow_mul]
  exact (p.density _ hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by positivity))

theorem Polynomial.frame (p : Polynomial A C) (ha : A.Late C α) (hu : 10 ≤ u)
    (he : u^20 ≤ exp u) : AtScale A u := by
  have h0 := p.start.le
  have hv := ha.h_le 0
  rw [Train.H,p.zero] at hv
  refine atScale ha ⟨hu,p.start,by linarith [(p.positive ha (le_refl 0)).1],hv,?_,?_,?_⟩ p.zero
  · intro x hx
    obtain ⟨ht,hn⟩ := p.positive ha hx
    have hb := (ha.large (A.o.T x) (by
      rw [Train.T,p.zero]; exact A.o.T_le h0 hx)).2.2.1
    have hj := A.o.npos (h0.trans hx)
    rw [← A.o.area_eq (h0.trans hx),exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
    rw [mul_comm]
    exact hn.trans (mul_le_mul_of_nonneg_left (hb.le.trans
      (exp_le_exp.mpr (by linarith))) hj.le)
  · intro x hx ht
    obtain ⟨hp,hn⟩ := p.positive ha hx
    rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _),mul_comm]
    apply hn.trans
    apply mul_le_mul_of_nonneg_left _ (A.o.npos (h0.trans hx)).le
    apply (pow_le_pow_left₀ (by linarith) ht 2).trans
    rwa [← pow_mul]
  · intro x hx ht
    have hp := (p.positive ha hx).1
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [Even.pow_abs (by decide : Even 10),← pow_mul]
    apply (p.twist x hx).trans
    apply (pow_le_pow_left₀ (by linarith) ht 11).trans
    rw [← pow_mul]

theorem Polynomial.horizon (p : Polynomial A C) (ha : A.Late C α) (hu : 10 ≤ u)
    (hb : 6*C ≤ u) (i : ℕ) (ht : A.T i = u^8) : A.T (i+1)+2 ≤ u^10 := by
  have hp : 1 ≤ u := by linarith
  have hn : 1 ≤ A.o.n (A.z i)*u^9 := by
    have hv := A.o.npos (A.starts i)
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
    rw [one_pow,mul_pow,← pow_mul]
    have hh := p.density _ (p.start.ge.trans (A.starts i))
    change 1 ≤ _ * A.T i^11 at hh
    rw [ht,← pow_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide)) (by positivity))
  have he := (energy_step (A.vpos i) (A.vlt i) (A.vlt (i+1)) (ha.bound i) (closed A.r i)).1
  rw [le_div_iff₀ ((A.vpos i).trans (A.vlt i))] at he
  have hs : 1 ≤ 3*A.H (i+1)*u^9 := hn.trans (mul_le_mul_of_nonneg_right
    (by have hh : A.o.n (A.z i) < A.H i := A.o.n_lt (A.starts i); linarith) (by positivity))
  have hd : 0 ≤ A.T (i+1) := by linarith [(ha.sizes (i+1)).1]
  have hq : 4 ≤ u^10 := by linarith [le_self_pow₀ hp (by decide : 10 ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left hs hd,hq,mul_le_mul_of_nonneg_right
    (show 6*(A.T (i+1)*A.H (i+1)) ≤ u by linarith [ha.energy (i+1)])
      (by positivity : 0 ≤ u^9)]

theorem eventually_strong (C : ℝ) (hl : 1 ≤ β) (hab : β < α) (hu : α < 2) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Train, Polynomial A C → L ≤ A.T 0 → Strong A C α β := by
  have hp := hl.trans hab.le
  filter_upwards [Train.large_enough hp hu C,threshold C hab] with L hL hT A p ht
  have ha : A.Late C α := ⟨p.toGood,hp,fun t hv => hL t (ht.trans hv)⟩
  refine ⟨ha,p.zero,hl,hu.le,?_,?_,p.separated⟩
  · intro u h h'
    obtain ⟨h1,_,h2,h3⟩ := hT u h (ht.trans h')
    exact ⟨p.frame ha h1 h3,h2⟩
  · intro i u h h'
    obtain ⟨h1,h2,_⟩ := hT u h (ht.trans ((A.time_mono.monotone (Nat.zero_le i)).trans h'.le))
    exact p.horizon ha h1 h2 i h'

theorem transverse (C : ℝ) (hl : 1 ≤ β) (hu : β < 2) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : Train, Polynomial A C → Polynomial B C →
      L ≤ A.T 0 → Same A.o B.o →
      |(phase A.r 0-A.r 0)-(phase B.r 0-B.r 0)| ≤
        exp (-(β*A.T 0))*|log (A.o.n 0)-log (B.o.n 0)| := by
  obtain ⟨α,hab,ha⟩ := exists_between hu
  filter_upwards [eventually_strong C hl hab ha] with L hL A B p q ht h
  have hz : A.T 0 = B.T 0 := by rw [Train.T,Train.T,p.zero,q.zero,h.areaTime]
  exact (hL A p ht).lipschitz (hL B q (ht.trans hz.le)) h

end
end Tidal.Transverse
