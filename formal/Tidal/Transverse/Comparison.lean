import Tidal.Transverse.Landing

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! Transverse Lipschitz estimates for the entire tail. Only two
orbits in the good set enter the comparison; no interval of good
initial values is required. -/

variable {A B : Train} {i : ℕ} {α β C t u M δ : ℝ}

theorem correction_small (h : A.Late C α) (i : ℕ) :
    |correction A.r i| ≤ A.B α i ∧
    |correction A.r (i+1)| + |defect A.r i| ≤ A.B α i :=
  ⟨h.shadow i,by
    have he : |correction A.r (i+1)| ≤ A.B α (i+1) := h.shadow _
    linarith only [he,h.cost i]⟩

theorem correction_zero (h : A.Late C α) : Tendsto (correction A.r) atTop (𝓝 0) := by
  have hp : 0 < α := by linarith [h.rate]
  have he : Tendsto (A.B α) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (A.diverges.const_mul_atTop hp))
  exact squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact h.shadow _) he

theorem budget_le (h : A.Late C α) (ht : t ≤ A.T i) : A.B α i ≤ budget α t :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht (by linarith [h.rate])))

theorem near_step (ha : A.Late C α) (hb : B.Late C α)
    (wa : AtScale A u) (wb : AtScale B u) (h : Same A.o B.o)
    (hd : Tiny (cost u) (delta A.o B.o)) (hc : A.T (i+1)+2 ≤ u^10)
    (hl : t ≤ A.T i) (hr : t ≤ B.T i) (hp : 0 ≤ t) (hα : α ≤ 2)
    (he : 1 ≤ cost u*|A.r i-1/2|) :
    (A.r i ≤ 1/2 ↔ B.r i ≤ 1/2) ∧
      stepCost A.r B.r i ≤ 3*cost u^491*budget α t*delta A.o B.o := by
  obtain ⟨σ,p⟩ := pair wa wb h hd hc hl hr
  have hm := p.start.touch ha hb wa wb hd
  have hn := p.stop.touch ha hb wa wb hd
  have hf := hm.branch he
  refine ⟨hf,?_⟩
  have hh := (hm.image hf).diff
  rw [mul_one] at hh
  have hv : exp (-(2*t)) ≤ budget α t :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hα hp))
  have hu : cost u^14 ≤ cost u^491 := pow_le_pow_right₀ hm.H.base (by decide)
  have hz := hd.pos
  have hm' := hm.H.pos
  have ht : 0 < budget α t := exp_pos _
  unfold stepCost
  have h1 := (defect_fit p hm hn hf).diff.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (pow_nonneg hm'.le _)) hz)
  have h2 := add_le_add ((correction_small ha i).2.trans (budget_le ha hl))
    ((correction_small hb i).2.trans (budget_le hb hr))
  have h3 := mul_le_mul h2 (hh.trans (mul_le_mul_of_nonneg_right hu hz)) (abs_nonneg _)
    (add_nonneg ht.le ht.le)
  linarith only [h1,h3]

theorem absorb (hu : 10 ≤ u) (h : 100000 ≤ (α-β)*u^2) (he : t = u^8) :
    6*cost u^491 * budget α t ≤ budget β t := by
  have hm := cost_ge hu
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 6 ≤ cost u by linarith) (by unfold cost; positivity : 0 ≤ cost u^491)) (by unfold budget; positivity)) ?_
  rw [← pow_succ',cost,← exp_nat_mul,budget,budget,← exp_add,exp_le_exp,he]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ u^6 by positivity),
    show 0 ≤ u^6 by positivity]

theorem far_step (ha : A.Late C α) (hb : B.Late C α)
    (hl : t ≤ A.T i) (hr : t ≤ B.T i) (hm : 10 ≤ M)
    (he : 6*M^491*budget α t ≤ budget β t) (hd : 1 ≤ M^30*δ) :
    |correction A.r i| + |correction B.r i| ≤ budget β t*δ := by
  have hu := pow_le_pow_right₀ (show 1 ≤ M by linarith) (by decide : 30 ≤ 491)
  have hj : 0 ≤ δ := (pos_of_mul_pos_right (zero_lt_one.trans_le hd) (by positivity)).le
  have hk := hd.trans (mul_le_mul_of_nonneg_right hu hj)
  have hp : 0 < budget α t := exp_pos _
  linarith only [((correction_small ha i).1.trans (budget_le ha hl)),
    ((correction_small hb i).1.trans (budget_le hb hr)),
    mul_le_mul_of_nonneg_right he hj,mul_le_mul_of_nonneg_left hk hp.le,hp]

structure Strong (A : Train) (C α β : ℝ) : Prop extends A.Late C α where
  zero : A.z 0 = 0
  lo : 1 ≤ β
  hi : α ≤ 2
  largeRoot : ∀ u ≥ 0, A.T 0 ≤ u^8 →
    AtScale A u ∧ 100000 ≤ (α-β)*u^2
  horizon : ∀ i u, 0 ≤ u → A.T i = u^8 → A.T (i+1)+2 ≤ u^10
  separated : ∀ i, 1 ≤ A.T i*|A.r i-1/2|

def Paid (A B : Train) (i : ℕ) (β t δ : ℝ) : Prop :=
  |correction A.r i| + |correction B.r i| ≤ budget β t*δ ∨
  (A.r i ≤ 1/2 ↔ B.r i ≤ 1/2) ∧ stepCost A.r B.r i ≤ budget β t*δ/2

theorem Paid.symm (h : Paid A B i β t δ) : Paid B A i β t δ := by
  rcases h with h|⟨hb,h⟩
  · left; rwa [add_comm]
  right
  refine ⟨hb.symm,?_⟩
  unfold stepCost at *
  rw [abs_sub_comm,add_comm (|correction B.r _| + _),abs_sub_comm (kasner _)]
  exact h

theorem Strong.step (ha : Strong A C α β) (hb : Strong B C α β) (h : Same A.o B.o)
    (hl : t = A.T i) (hr : t ≤ B.T i) :
    Paid A B i β t (delta A.o B.o) := by
  have hp : 0 < t := by linarith [(ha.sizes i).1]
  obtain ⟨u,hu,hu'⟩ : ∃ u : ℝ, 0 < u ∧ t = u^8 :=
    ⟨exp (log t/8),exp_pos _,by rw [← exp_nat_mul]; norm_num; field_simp; rw [exp_log hp]⟩
  have hz : A.T 0 = B.T 0 := by rw [Train.T,Train.T,ha.zero,hb.zero,h.areaTime]
  have ht : A.T 0 ≤ u^8 := by rw [← hu',hl]; exact A.time_mono.monotone (Nat.zero_le _)
  obtain ⟨wa,hn⟩ := ha.largeRoot u hu.le ht
  have wb := (hb.largeRoot u hu.le (hz ▸ ht)).1
  have he := absorb wa.big hn hu'
  rcases lt_or_ge (cost u^30*delta A.o B.o) 1 with hd|hd
  · have hg : 1 ≤ cost u*|A.r i-1/2| := by
      apply (ha.separated i).trans
      exact mul_le_mul_of_nonneg_right (by rw [← hl,hu']; exact cost_pow wa.big (by decide))
        (abs_nonneg _)
    obtain ⟨hf,hf'⟩ := near_step ha.toLate hb.toLate wa wb h
      ⟨cost_ge wa.big,deltapos ..,hd⟩ (ha.horizon i u hu.le (hl.symm.trans hu')) hl.le hr hp.le ha.hi hg
    exact Or.inr ⟨hf,by linarith only [hf',mul_le_mul_of_nonneg_right he (deltapos A.o B.o)]⟩
  exact Or.inl (far_step ha.toLate hb.toLate hl.le hr (cost_ge wa.big) he hd)

theorem Strong.spacing (ha : Strong A C α β) (i : ℕ) : A.T i+1 ≤ A.T (i+1) := by
  obtain ⟨ht,_,hb,_⟩ := ha.sizes i
  exact ha.toGood.spacing i ht hb

/-- A global estimate on a possibly disconnected subset of one line.
The loss in the exponent from 2 to β can be arbitrarily small. -/
theorem Strong.lipschitz (ha : Strong A C α β) (hb : Strong B C α β) (h : Same A.o B.o) :
    |(phase A.r 0-A.r 0) - (phase B.r 0-B.r 0)| ≤ exp (-(β*A.T 0))*delta A.o B.o := by
  let T := fun j => min (A.T j) (B.T j)
  have hz : A.T 0 = B.T 0 := by rw [Train.T,Train.T,ha.zero,hb.zero,h.areaTime]
  have h0 : T 0 = A.T 0 := min_eq_left hz.le
  have he (i : ℕ) : T i+1 ≤ T (i+1) :=
    le_min ((add_le_add_left (min_le_left ..) _).trans (ha.spacing i))
      ((add_le_add_left (min_le_right ..) _).trans (hb.spacing i))
  rw [← h0]
  apply Shadow.compare (B := fun j => budget β (T j)*delta A.o B.o) A.observed B.observed
    (correction_zero ha.toLate) (correction_zero hb.toLate)
    (fun _ => mul_nonneg (exp_pos _).le (deltapos ..))
  intro j
  have hp : Paid A B j β (T j) (delta A.o B.o) := by
    rcases le_total (A.T j) (B.T j) with hl|hr
    · exact ha.step hb h (min_eq_left hl) (min_le_right ..)
    · rw [← delta_symm]
      exact (hb.step ha h.symm (min_eq_right hr) (min_le_left ..)).symm
  rcases hp with hp|⟨hl,hr⟩
  · exact Or.inl hp
  right
  refine ⟨hl,?_⟩
  linarith only [hr,mul_le_mul_of_nonneg_right (budget_half ha.lo (he j)) (deltapos A.o B.o)]

end
end Tidal.Transverse
