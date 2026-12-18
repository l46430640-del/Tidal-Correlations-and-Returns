import Tidal.Transverse.Fit

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! Compare increments on intervals with different endpoints. -/

def Rate (f : ℝ → ℝ) (x y B : ℝ) : Prop :=
  ∀ t ∈ Icc x y, ∃ v, HasDerivAt f v t ∧ |v| ≤ B

variable {f g : ℝ → ℝ} {a b c d x y M δ E : ℝ} {k : ℕ}

theorem Rate.edge (hf : Rate f a b M) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x-f y| ≤ M*|x-y| := by
  rcases le_total x y with hh|hh
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hh)]
    exact inc_bound hh fun _ ht => hf _ ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    exact inc_bound hh fun _ ht => hf _ ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩

theorem increments (hd : Tiny M δ) (he : 0 ≤ E)
    (hab : a ≤ b) (hcd : c ≤ d) (hX : b-a ≤ M) (hY : d-c ≤ M)
    (h0 : |a-c| ≤ M^3*δ) (h1 : |b-d| ≤ M^3*δ) (hov : max a c ≤ min b d)
    (hf : Rate f a b (M^k*E)) (hg : Rate g c d (M^k*E))
    (hc : Rate (fun t => f t-g t) (max a c) (min b d) (M^k*E*δ)) :
    Fit M δ (k+4) E (f b-f a) (g d-g c) := by
  have hm : 1 ≤ M := by linarith [hd.big]
  have hp := hd.pos
  have hs : M ≤ M^3 := le_self_pow₀ hm (by decide)
  have hl : M ≤ M^4 := le_self_pow₀ hm (by decide)
  have hkle : M^k*E*M ≤ M^(k+4)*E := by
    rw [pow_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) he
  refine ⟨hd.big,hp,he,(inc_bound hab hf).trans
    ((mul_le_mul_of_nonneg_left hX (by positivity)).trans hkle),
    (inc_bound hcd hg).trans ((mul_le_mul_of_nonneg_left hY (by positivity)).trans hkle),?_⟩
  let l := max a c
  let r := min b d
  have hr : r-l ≤ M := (sub_le_sub (min_le_left ..) (le_max_left ..)).trans hX
  have hh := (inc_bound hov hc).trans (mul_le_mul_of_nonneg_left (hr.trans hs) (by positivity))
  have h2 : |f l-f a| ≤ M^k*E*(M^3*δ) := by
    refine (hf.edge ⟨le_max_left ..,hov.trans (min_le_left ..)⟩ (left_mem_Icc.mpr hab)).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ h0) (by positivity))
    rcases le_total a c with h|h <;> simp [h,abs_sub_comm]
  have h3 : |g l-g c| ≤ M^k*E*(M^3*δ) := by
    refine (hg.edge ⟨le_max_right ..,hov.trans (min_le_right ..)⟩ (left_mem_Icc.mpr hcd)).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ h0) (by positivity))
    rcases le_total a c with h|h <;> simp [h]
  have h4 : |f r-f b| ≤ M^k*E*(M^3*δ) := by
    refine (hf.edge ⟨(le_max_left ..).trans hov,min_le_left ..⟩ (right_mem_Icc.mpr hab)).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity))
    rcases le_total b d with h|h <;> simp [h,abs_sub_comm]
  have h5 : |g r-g d| ≤ M^k*E*(M^3*δ) := by
    refine (hg.edge ⟨(le_max_right ..).trans hov,min_le_right ..⟩ (right_mem_Icc.mpr hcd)).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity))
    rcases le_total b d with h|h <;> simp [h]
  change |(f r-g r)-(f l-g l)| ≤ M^k*E*δ*M^3 at hh
  have hu : 5*(M^k*E*(M^3*δ)) ≤ M^(k+4)*E*δ := by
    rw [pow_add,show M^4 = M^3*M by ring]
    linarith only [mul_le_mul_of_nonneg_right (show 5 ≤ M by linarith [hd.big])
      (by positivity : 0 ≤ M^k*E*(M^3*δ))]
  rw [abs_le] at h2 h3 h4 h5 hh ⊢
  constructor <;> linarith only [h2,h3,h4,h5,hh,hu]

structure Strand (a : Train) (i : ℕ) (u t σ : ℝ) : Prop extends AtScale a u where
  orient : σ = 1 ∨ σ = -1
  forward : σ*a.o.p (a.z i) = a.v i
  after : t ≤ a.T i
  cap : a.T (i+1) ≤ u^10

structure Pair (a b : Train) (i : ℕ) (u t σ : ℝ) : Prop where
  left : Strand a i u t σ
  right : Strand b i u t σ
  same : Same a.o b.o
  tiny : Tiny (cost u) (delta a.o b.o)
  start : Match a b i u
  stop : Match a b (i+1) u

section Trains
variable {A B : Train} {i : ℕ} {u t σ : ℝ}

theorem pair (ha : AtScale A u) (hb : AtScale B u) (h : Same A.o B.o)
    (hd : Tiny (cost u) (delta A.o B.o)) (hc : A.T (i+1)+2 ≤ u^10)
    (hl : t ≤ A.T i) (hr : t ≤ B.T i) : ∃ σ, Pair A B i u t σ := by
  obtain ⟨σ,hσ,h1,h2⟩ := faces h ha.zero hb.zero i
  have hf := matched ha hb h hd hc
  exact ⟨σ,⟨ha,hσ,h1,hl,hf.capA⟩,⟨hb,hσ,h2,hr,hf.capB⟩,h,hd,
    matched ha hb h hd (by linarith only [hc,A.time_mono (Nat.lt_succ_self i)]),hf⟩

theorem Strand.reverse (p : Strand A i u t σ) :
    σ*A.o.p (A.z (i+1)) = -A.v (i+1) := by
  have hp : 0 < σ*A.o.p (A.z i) := p.forward.symm ▸ A.vpos i
  have hu := (A.chain i).reversal
  rcases p.orient with rfl|rfl <;> norm_num at hp ⊢
  · rw [Train.v,abs_of_neg (neg_of_mul_neg_right hu hp.le),neg_neg]
  · rw [Train.v,abs_of_pos (pos_of_mul_neg_right hu hp.le)]

theorem Strand.point (p : Strand A i u t σ) (hx : x ∈ Icc (A.z i) (A.z (i+1))) :
    0 ≤ x ∧ t ≤ A.o.T x ∧ A.o.T x ≤ u^10 ∧ 0 ≤ σ*A.o.s x := by
  refine ⟨(p.start.ge.trans (A.starts i)).trans hx.1,
    p.after.trans (A.o.T_le (A.starts i) hx.1),
    (A.o.T_le ((A.starts i).trans hx.1) hx.2).trans p.cap,?_⟩
  have hp : 0 < σ*A.o.p (A.z i) := p.forward.symm ▸ A.vpos i
  apply nonneg_of_mul_nonneg_right _ hp
  rcases p.orient with rfl|rfl <;> simpa using (A.chain i).sign _ hx

theorem Strand.length (p : Strand A i u t σ) : A.z (i+1)-A.z i ≤ cost u :=
  (sub_le_self _ (p.start.ge.trans (A.starts i))).trans
    (p.toWindow.duration (p.start.ge.trans (A.starts (i+1))) p.cap)

theorem Pair.overlap (p : Pair A B i u t σ) :
    max (A.z i) (B.z i) ≤ min (A.z (i+1)) (B.z (i+1)) := by
  have he := abs_lt.mp (p.start.time.trans_lt (p.tiny.small (by decide : 3 ≤ 30)))
  rw [max_le_iff,le_min_iff,le_min_iff]
  exact ⟨⟨(A.chain i).ordered.le,by linarith [p.right.apart i]⟩,
    by linarith [p.left.apart i],(B.chain i).ordered.le⟩

theorem Pair.increments (p : Pair A B i u t σ) (he : 0 ≤ E)
    (hf : Rate f (A.z i) (A.z (i+1)) (cost u^k*E))
    (hg : Rate g (B.z i) (B.z (i+1)) (cost u^k*E))
    (h : ∀ x ∈ Icc (A.z i) (A.z (i+1)), x ∈ Icc (B.z i) (B.z (i+1)) →
      ∃ v w, HasDerivAt f v x ∧ HasDerivAt g w x ∧
        Fit (cost u) (delta A.o B.o) k E v w) :
    Fit (cost u) (delta A.o B.o) (k+4) E
      (f (A.z (i+1))-f (A.z i)) (g (B.z (i+1))-g (B.z i)) := by
  refine Transverse.increments p.tiny he (A.chain i).ordered.le (B.chain i).ordered.le
    p.left.length p.right.length p.start.time p.stop.time p.overlap hf hg ?_
  intro x hx
  obtain ⟨v,w,hv,hw,he'⟩ := h x
    ⟨(le_max_left ..).trans hx.1,hx.2.trans (min_le_left ..)⟩
    ⟨(le_max_right ..).trans hx.1,hx.2.trans (min_le_right ..)⟩
  exact ⟨_,hv.sub hw,he'.diff⟩

end Trains

end
end Tidal.Transverse
