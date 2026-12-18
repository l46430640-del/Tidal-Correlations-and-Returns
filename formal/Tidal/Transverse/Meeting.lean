import Tidal.Transverse.Window

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! When two trains are close, compare the earlier of two matching
zeros with the final monotone part of the other passage. No implicit
function theorem for an entire itinerary is needed. -/

theorem inc_bound {x y M : ℝ} {f : ℝ → ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ v, HasDerivAt f v t ∧ |v| ≤ M) :
    |f y-f x| ≤ M*(y-x) := by
  have h1 := deriv_compare (f := f) (g := fun t => M*t) hxy fun t ht => by
    obtain ⟨v,hv,hv'⟩ := h t ht
    exact ⟨_,_,hv,(hasDerivAt_id' t).const_mul M,by simpa using (abs_le.mp hv').2⟩
  have h2 := deriv_compare (g := f) (f := fun t => -M*t) hxy fun t ht => by
    obtain ⟨v,hv,hv'⟩ := h t ht
    exact ⟨_,_,(hasDerivAt_id' t).const_mul (-M),hv,by simpa using (abs_le.mp hv').1⟩
  rw [abs_le]
  constructor <;> linarith

variable {a b : Train} {u x y σ C α : ℝ}

structure AtScale (a : Train) (u : ℝ) : Prop extends Window a.o u where
  zero : a.z 0 = 0
  apart : ∀ i, a.z i + 1 ≤ a.z (i+1)
  speed : ∀ i, 1 ≤ a.v i*a.T i^2

theorem atScale (h : a.Late C α) (w : Window a.o u) (hz : a.z 0 = 0) : AtScale a u := by
  refine ⟨w,hz,?_,h.speed⟩
  intro i
  have h0 : 0 ≤ a.z i := w.start.ge.trans (a.starts i)
  obtain ⟨ht,_,hb,_⟩ := h.sizes i
  have hp := deriv_compare (f := a.o.T) (g := id) (a.chain i).ordered.le fun t ht => by
    have hv := (a.starts i).trans ht.1
    exact ⟨_,_,a.o.dT hv,hasDerivAt_id t,(a.o.n_lt hv).le.trans (w.h_le (h0.trans ht.1))⟩
  change a.T (i+1)-a.T i ≤ a.z (i+1)-a.z i at hp
  linarith only [hp,h.spacing i ht hb]

def Faces (a b : Train) (i : ℕ) (σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ σ*a.o.p (a.z i) = a.v i ∧ σ*b.o.p (b.z i) = b.v i

theorem faces (h : Same a.o b.o) (ha : a.z 0 = 0) (hb : b.z 0 = 0) (i : ℕ) :
    ∃ σ, Faces a b i σ := by
  induction i with
  | zero =>
    rcases le_total 0 (b.o.p 0) with hp|hp
    · exact ⟨1,Or.inl rfl,by simp [Train.v,ha,h.momentum,abs_of_nonneg hp],
        by simp [Train.v,hb,abs_of_nonneg hp]⟩
    · exact ⟨-1,Or.inr rfl,by simp [Train.v,ha,h.momentum,abs_of_nonpos hp],
        by simp [Train.v,hb,abs_of_nonpos hp]⟩
  | succ i ih =>
    obtain ⟨s,hq,h1,h2⟩ := ih
    have aux (c : Train) (hc : s*c.o.p (c.z i) = c.v i) :
        -s*c.o.p (c.z (i+1)) = c.v (i+1) := by
      have hp : 0 < s*c.o.p (c.z i) := hc.symm ▸ c.vpos i
      have hu := (c.chain i).reversal
      rcases hq with rfl|rfl <;> norm_num at hp ⊢
      · rw [Train.v,abs_of_neg (neg_of_mul_neg_right hu hp.le)]
      · rw [Train.v,abs_of_pos (pos_of_mul_neg_right hu hp.le)]
    exact ⟨-s,by rcases hq with rfl|rfl <;> norm_num,aux a h1,aux b h2⟩

theorem end_slope (a : Train) (i : ℕ) (hσ : σ = 1 ∨ σ = -1)
    (he : σ*a.o.p (a.z (i+1)) = a.v (i+1)) (hx : x ∈ Icc (a.z i) (a.z (i+1))) :
    σ*a.o.p x*(a.z (i+1)-x) ≤ |a.o.s x| := by
  have hs : σ*a.o.p (a.z i) < 0 := by
    have ht : σ*a.o.p (a.z (i+1)) > 0 := by rw [he]; exact a.vpos _
    have hr := (a.chain i).reversal
    rcases hσ with rfl|rfl <;> norm_num at ht ⊢
    · exact neg_of_mul_neg_left hr ht.le
    · exact pos_of_mul_neg_left hr ht.le
  have hl := deriv_compare (f := fun t => σ*a.o.p x*t) (g := fun t => σ*a.o.s t) hx.2 fun t ht => by
    have hm := (a.chain i).falling.antitoneOn hx ⟨hx.1.trans ht.1,ht.2⟩ ht.1
    refine ⟨_,_, (hasDerivAt_id' t).const_mul _, (a.o.flow _
      ((a.starts i).trans (hx.1.trans ht.1))).hs.const_mul _,?_⟩
    rw [mul_one]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hs)
    rcases hσ with rfl|rfl <;> linarith only [hm]
  rw [(a.chain i).right] at hl
  rcases hσ with rfl|rfl <;> linarith only [hl,le_abs_self (a.o.s x),neg_le_abs (a.o.s x)]

structure Tiny (M δ : ℝ) : Prop where
  big : 10 ≤ M
  pos : 0 ≤ δ
  close : M^30 * δ < 1

variable {M δ : ℝ}

theorem Tiny.small (h : Tiny M δ) {k : ℕ} (hk : k ≤ 30) : M^k*δ < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ M by linarith [h.big]) hk) h.pos) h.close

theorem AtScale.speed_min (ha : AtScale a u) {i : ℕ} (ht : a.T i ≤ u^10) :
    1 ≤ a.v i * cost u := by
  have ht' : 0 ≤ a.T i := ha.area.trans (a.o.T_le ha.start.le (ha.start.ge.trans (a.starts i)))
  refine (ha.speed i).trans (mul_le_mul_of_nonneg_left ?_ (a.vpos i).le)
  refine (pow_le_pow_left₀ ht' ht 2).trans ?_
  rw [← pow_mul]
  exact cost_pow ha.big le_rfl

theorem short_delay (hd : Tiny M δ) {v p t : ℝ} (ht : 0 ≤ t) (hv : 1 ≤ v*M)
    (hp : |v-p| ≤ M*δ) (hs : p*t ≤ M*δ) : t ≤ M^3*δ := by
  have hm : 0 < M := by linarith [hd.big]
  have hl : 1 ≤ 2*M*p := by
    have hh := hd.small (by decide : 3 ≤ 30)
    linarith only [hv, mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hm.le,
      mul_le_mul_of_nonneg_left (show 2 ≤ M by linarith [hd.big])
        (mul_nonneg (sq_nonneg M) hd.pos),hh]
  linarith only [mul_le_mul_of_nonneg_right hl ht,mul_le_mul_of_nonneg_left hs hm.le,
    mul_le_mul_of_nonneg_left (show 2 ≤ M by linarith [hd.big]) (mul_nonneg (sq_nonneg M) hd.pos)]

theorem lag {i : ℕ} (ha : AtScale a u) (h : Faces a b (i+1) σ)
    (hd : Tiny (cost u) δ) (ht : a.T (i+1) ≤ u^10)
    (hx : a.z (i+1) ∈ Icc (b.z i) (b.z (i+1)))
    (hp : X a.o b.o (a.z (i+1)) ≤ cost u*δ)
    (hs : Y a.o b.o (a.z (i+1)) ≤ cost u*δ) :
    b.z (i+1)-a.z (i+1) ≤ cost u^3*δ := by
  have he := (a.chain i).right
  have hg := end_slope b i h.1 h.2.2 hx
  refine short_delay hd (sub_nonneg.mpr hx.2) (ha.speed_min ht)
    (p := σ*b.o.p (a.z (i+1))) ?_ (hg.trans ?_)
  · rw [← h.2.1,← mul_sub,abs_mul,show |σ| = 1 by rcases h.1 with rfl|rfl <;> norm_num,one_mul]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hp)
  · unfold Y at hs
    rw [he,zero_sub,abs_neg] at hs
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((le_add_of_nonneg_right
      (abs_nonneg _)).trans hs)

theorem meetings (ha : AtScale a u) (hb : AtScale b u) (h : Same a.o b.o)
    (hd : Tiny (cost u) (delta a.o b.o)) {i : ℕ} (ht : a.T i+1 ≤ u^10) :
    |a.z i-b.z i| ≤ cost u^3*delta a.o b.o := by
  have hm : 0 < cost u := exp_pos _
  have hh := hd.pos
  induction i with
  | zero => rw [ha.zero,hb.zero,sub_self,abs_zero]; positivity
  | succ i ih =>
    have h1 := ih (by linarith only [ht,a.time_mono (Nat.lt_succ_self i)])
    have h2 := lt_of_le_of_lt h1 (hd.small (by decide : 3 ≤ 30))
    obtain ⟨s,hs⟩ := faces h ha.zero hb.zero (i+1)
    have hh' := hd.small (by decide : 1 ≤ 30)
    rw [pow_one] at hh'
    have hf (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ a.z (i+1)) :=
      ha.toWindow.close hb.toWindow h hh' hx
        (show a.o.T x+1 ≤ u^10 from le_trans
          (add_le_add_left (a.o.T_le (ha.valid hx) hy) _) ht)
    rcases le_total (a.z (i+1)) (b.z (i+1)) with he|he
    · obtain ⟨_,hp,hq⟩ := hf _ (ha.start.ge.trans (a.starts _)) le_rfl
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
      exact lag ha hs hd (by linarith) ⟨by linarith [ha.apart i,neg_le_abs (a.z i-b.z i)],he⟩ hp hq
    · obtain ⟨ht',hp,hq⟩ := hf _ (hb.start.ge.trans (b.starts _)) he
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      exact lag (b := a) (i := i) hb (σ := s) ⟨hs.1,hs.2.2,hs.2.1⟩ hd ht'
        ⟨by linarith [hb.apart i,le_abs_self (a.z i-b.z i)],he⟩
        (by simpa only [X,abs_sub_comm] using hp) (by simpa only [Y,abs_sub_comm] using hq)

theorem Window.change {o : Orbit} (h : Window o u) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |o.T x-o.T y| ≤ |x-y| ∧ |o.h x-o.h y| ≤ |x-y| ∧ |o.p x-o.p y| ≤ 2*|x-y| := by
  suffices hh : ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      |o.T s-o.T r| ≤ |s-r| ∧ |o.h s-o.h r| ≤ |s-r| ∧ |o.p s-o.p r| ≤ 2*|s-r| by
    rcases le_total y x with he|he
    · exact hh y x hy he
    · simpa only [abs_sub_comm] using hh x y hx he
  intro r s hr hrs
  rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
  have hj (t : ℝ) (ht : 0 ≤ t) : o.j t^2 ≤ 1 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) ((o.j_lt (h.valid ht)).le.trans (h.h_le ht)) 2
    simpa using he
  refine ⟨?_,?_,?_⟩
  · simpa using inc_bound (f := o.T) (M := 1) hrs fun t ht => by
      have hv := h.valid (hr.trans ht.1)
      exact ⟨_,o.dT hv,by rw [abs_of_pos (o.npos hv)]; exact (o.n_lt hv).le.trans (h.h_le (hr.trans ht.1))⟩
  · simpa using inc_bound (f := o.h) (M := 1) hrs fun t ht => by
      have hv := hr.trans ht.1
      refine ⟨_,o.dh (h.valid hv),?_⟩
      rw [abs_le]
      constructor <;> linarith only [hj t hv,sq_nonneg (o.j t)]
  · apply inc_bound hrs
    intro t ht
    have hv := hr.trans ht.1
    refine ⟨_,(o.flow _ (h.valid hv)).hp,?_⟩
    change |force o t| ≤ 2
    obtain ⟨he,hf,_⟩ := wall_eq (h.valid hv)
    have ha := (h.small _ hv).trans ((o.n_lt (h.valid hv)).le.trans (h.h_le hv))
    have hs := pow_le_pow_left₀ (o.rpos (h.valid hv)).le ha 2
    rw [abs_le]
    constructor <;> linarith only [he,hf,hs,hj _ hv,show 0 < plus o t from exp_pos _,
      show 0 < minus o t from exp_pos _]

structure Match (a b : Train) (i : ℕ) (u : ℝ) : Prop where
  time : |a.z i-b.z i| ≤ cost u^3 * delta a.o b.o
  capA : a.T i ≤ u^10
  capB : b.T i ≤ u^10
  energy : |a.H i-b.H i| ≤ cost u^4 * delta a.o b.o
  speed : |a.v i-b.v i| ≤ cost u^4 * delta a.o b.o

theorem matched (ha : AtScale a u) (hb : AtScale b u) (h : Same a.o b.o)
    (hd : Tiny (cost u) (delta a.o b.o)) {i : ℕ} (ht : a.T i+2 ≤ u^10) : Match a b i u := by
  have hm : 1 ≤ cost u := by linarith [hd.big]
  have hh := hd.pos
  have hy := ha.start.ge.trans (a.starts i)
  have hz := hb.start.ge.trans (b.starts i)
  have h1 := meetings ha hb h hd (i := i) (by linarith)
  have h2 := hd.small (by decide : 1 ≤ 30)
  rw [pow_one] at h2
  obtain ⟨_,hp,hq⟩ := ha.toWindow.close hb.toWindow h h2 hy
    (show a.T i+1 ≤ u^10 by linarith)
  obtain ⟨ht',he,hv⟩ := hb.toWindow.change hy hz
  have hs : cost u*delta a.o b.o + 2*(cost u^3*delta a.o b.o) ≤ cost u^4*delta a.o b.o := by
    linarith only [mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : 3 ≠ 0)) hh,
      mul_le_mul_of_nonneg_right (show 3 ≤ cost u by linarith [hd.big]) (mul_nonneg (pow_nonneg (by linarith : 0 ≤ cost u) 3) hh)]
  unfold X at hp
  unfold Y at hq
  have hn := abs_nonneg (a.o.n (a.z i)-b.o.n (a.z i))
  have ha' := abs_nonneg (a.o.h (a.z i)-b.o.h (a.z i))
  have hb' := abs_nonneg (a.o.p (a.z i)-b.o.p (a.z i))
  refine ⟨h1,by linarith,?_,?_,?_⟩
  · unfold Train.T at ht ⊢
    linarith only [h1,h2,ht,ht',hq,hd.small (by decide : 3 ≤ 30),
      abs_nonneg (a.o.s (a.z i)-b.o.s (a.z i)),abs_nonneg (ψ a.o (a.z i)-ψ b.o (a.z i)),
      neg_le_abs (a.o.T (a.z i)-b.o.T (a.z i)),neg_le_abs (b.o.T (a.z i)-b.o.T (b.z i))]
  · refine (abs_sub_le _ (b.o.h (a.z i)) _).trans ?_
    unfold Train.H
    linarith only [h1,he,hs,hp,hb',hn,abs_nonneg (a.z i-b.z i)]
  · refine (abs_abs_sub_abs_le_abs_sub ..).trans ((abs_sub_le _ (b.o.p (a.z i)) _).trans ?_)
    linarith only [h1,hv,hs,hp,ha',hn]

end
end Tidal.Transverse
