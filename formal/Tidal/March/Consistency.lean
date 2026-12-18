import Tidal.March.Bounds

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! The step quotient at any order is a smooth function of that many
derivatives of the row and of its two spatial difference quotients. -/

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι}
  {k : ℕ} {B M h L τ P δ : ℝ}

abbrev Triple (ι : Type) := Vec ι × Vec ι × Vec ι

def samples (h : ℝ) (f : Row ι) (x : ℝ) : Triple ι :=
  (f x,sec h f x,sec (-h) f x)

def combine (E : Law ι) (L : ℝ) (u : Triple ι) :=
  E.F u.1 + (L/2) • (u.2.1-u.2.2) - E.V u.1*((1/2:ℝ) • (u.2.1+u.2.2))

theorem samples_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (samples h f) :=
  hf.prodMk ((sec_smooth hf _).prodMk (sec_smooth hf _))

theorem combine_smooth (E : Law ι) (L : ℝ) : ContDiff ℝ ∞ (combine E L) := by
  unfold combine
  have hv := E.velocity
  have hF := E.force
  fun_prop

theorem rate_lift (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (rate E h L f) x =
      lift (combine E L) k (list k (samples h f) x) :=
  lift_eq (combine_smooth E L) (samples_smooth hf h) _ _

theorem samples_eq (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (samples h f) x =
      (iteratedDeriv k f x,iteratedDeriv k (sec h f) x,iteratedDeriv k (sec (-h) f) x) := by
  induction k generalizing x with
  | zero => simp [samples]
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    exact ((next hf k x).prodMk ((next (sec_smooth hf h) k x).prodMk
      (next (sec_smooth hf (-h)) k x))).deriv

theorem rate_bound (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {τ : ℝ}, τ ≠ 0 → ∀ n : ℕ, n*|τ| ≤ δ →
      ∀ x, ‖iteratedDeriv k (rate E (τ*L) L (rows E L τ f n)) x‖ ≤ K := by
  obtain ⟨M,hM,hm⟩ := all_orders c s (k+1)
  obtain ⟨K,hK,h⟩ := outer (combine_smooth E L) k hM
  refine ⟨K,hK,fun {τ} ht n hn x => ?_⟩
  have hf := rows_smooth (E := E) (L := L) (τ := τ) s.smooth n
  apply h (samples_smooth hf (τ*L)) _ x
  intro j hj y
  have he := hm ht n hn (j+1) (Nat.succ_le_succ hj)
  have ha := mul_ne_zero ht c.width.ne'
  rw [samples_eq hf,Prod.norm_def,Prod.norm_def]
  exact max_le (hm ht n hn j (by omega) y)
    (max_le (sec_bound hf he y ha) (sec_bound hf he y (neg_ne_zero.mpr ha)))

theorem sample_bound (hf : ContDiff ℝ ∞ f) (hb : CBound (k+1) f B) (hB : 0 ≤ B)
    (hh : h ≠ 0) (x : ℝ) :
    ‖list k (samples h f) x‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  have he := hb (i.val+1) (by omega)
  rw [list,samples_eq hf,Prod.norm_def,Prod.norm_def]
  exact max_le (hb _ (by omega) x)
    (max_le (sec_bound hf he x hh) (sec_bound hf he x (neg_ne_zero.mpr hh)))

theorem sample_sub {g : Row ι} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (k : ℕ) (x : ℝ) :
    list k (samples h f) x - list k (samples h g) x = list k (samples h (f-g)) x := by
  have hs : samples h (f-g) = samples h f - samples h g := by
    funext y
    simp only [samples,sec,Pi.sub_apply,Pi.smul_apply,Prod.mk_sub_mk]
    simp only [smul_sub]
    congr 1; congr 1 <;> abel
  rw [hs]
  funext i
  exact (iteratedDeriv_sub (grade (samples_smooth hf h) i.val x)
    (grade (samples_smooth hg h) i.val x)).symm

theorem response (E : Law ι) (hB : 1 ≤ B) (L : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Row ι} {h D : ℝ}, h ≠ 0 → 0 ≤ D →
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      CBound (k+1) f B → CBound (k+1) g B → CBound (k+1) (f-g) D →
      ∀ x, ‖iteratedDeriv k (rate E h L f) x - iteratedDeriv k (rate E h L g) x‖ ≤ C*D := by
  obtain ⟨C,hC⟩ := (lift_smooth (combine_smooth E L) k).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall 0 B) (isCompact_closedBall _ _)
  refine ⟨C,C.coe_nonneg,fun {f g h D} hh hD hf hg ha hb hd x => ?_⟩
  have hbp : 0 ≤ B := by linarith
  rw [rate_lift hf,rate_lift hg]
  have hp (r : Row ι) (hu : ContDiff ℝ ∞ r) (hv : CBound (k+1) r B) :
      list k (samples h r) x ∈ Metric.closedBall 0 B := by
    simpa [Metric.mem_closedBall] using sample_bound hu hv hbp hh x
  apply (hC.norm_sub_le (hp _ hf ha) (hp _ hg hb)).trans
  rw [sample_sub hf hg]
  exact mul_le_mul_of_nonneg_left
    (sample_bound (f := f-g) (hf.sub hg) hd hD hh x) C.coe_nonneg

variable {Y : Type} [NormedAddCommGroup Y] {n m : ℕ}

theorem telescope (u : ℕ → Y) {R : ℝ}
    (h : ∀ j, min m n ≤ j → j < max m n → ‖u (j+1)-u j‖ ≤ R) :
    ‖u m-u n‖ ≤ |(m:ℝ)-n| * R := by
  have aux (a b : ℕ) (hab : a ≤ b)
      (hh : ∀ j, a ≤ j → j < b → ‖u (j+1)-u j‖ ≤ R) :
      ‖u b-u a‖ ≤ ((b:ℝ)-a)*R := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [← sub_add_sub_cancel (u (b+1)) (u b)]
      apply (norm_add_le _ _).trans
      have ht := ih fun j hj h' => hh j hj (by omega)
      push_cast
      linarith [hh b hb (Nat.lt_succ_self _)]
  rcases le_total m n with hm|hm
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm))]
    exact aux m n hm (by simpa [min_eq_left hm,max_eq_right hm] using h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm))]
  exact aux n m hm (by simpa [min_eq_right hm,max_eq_left hm] using h)

theorem changes (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {τ : ℝ} {m n : ℕ}, τ ≠ 0 → m*|τ| ≤ δ → n*|τ| ≤ δ →
      CBound k (rows E L τ f m - rows E L τ f n) (|(m:ℝ)-n| * |τ| * D) := by
  choose a ha hb using rate_bound c s
  obtain ⟨K,hK⟩ := ((finite_Iic k).image a).bddAbove
  refine ⟨max K 0,le_max_right _ _,fun {τ m n} ht hm hn i hi x => ?_⟩
  have hs (j) := rows_smooth (E := E) (L := L) (τ := τ) s.smooth j
  rw [iteratedDeriv_sub (grade (hs m) i x) (grade (hs n) i x),mul_assoc]
  apply telescope (fun j => iteratedDeriv i (rows E L τ f j) x)
  intro j _ hj
  have he : j*|τ| ≤ δ := by
    rcases lt_max_iff.mp hj with h|h
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) (abs_nonneg τ)).trans hm
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) (abs_nonneg τ)).trans hn
  rw [rows,update_eq (hs j),add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((hb i ht j he x).trans ((hK ⟨i,hi,rfl⟩).trans (le_max_left _ _))) (abs_nonneg _)

theorem temporal (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ} {m n : ℕ}, τ ≠ 0 → m*|τ| ≤ δ → n*|τ| ≤ δ →
      ∀ x, ‖iteratedDeriv k (rows E L τ f m) x - iteratedDeriv k (rows E L τ f n) x -
        (((m:ℝ)-n)*τ) • iteratedDeriv k (rate E (τ*L) L (rows E L τ f n)) x‖ ≤
          C*(((m:ℝ)-n)*τ)^2 := by
  obtain ⟨D,hD,hd⟩ := changes c s (k+1)
  obtain ⟨M,hM,hm⟩ := all_orders c s (k+1)
  obtain ⟨K,hK,hb⟩ := response E hM L k
  refine ⟨K*D,by positivity,fun {τ m n} ht h₁ h₂ x => ?_⟩
  let u (j : ℕ) := iteratedDeriv k (rows E L τ f j) x
  let r (j : ℕ) := iteratedDeriv k (rate E (τ*L) L (rows E L τ f j)) x
  have hs (j) := rows_smooth (E := E) (L := L) (τ := τ) s.smooth j
  have he (j) : u (j+1) = u j + τ • r j := by
    unfold u r
    rw [rows,update_eq (hs j)]
  have ht' : K*D*(((m:ℝ)-n)*τ)^2 =
      |(m:ℝ)-n| * (|τ| * (K*(|(m:ℝ)-n| * |τ| * D))) := by
    rw [mul_pow,← sq_abs ((m:ℝ)-n),← sq_abs τ]
    ring
  change ‖u m-u n-(((m:ℝ)-n)*τ) • r n‖ ≤ _
  rw [ht',sub_mul,sub_smul,sub_sub_sub_comm]
  apply telescope (fun j => u j - (j*τ) • r n)
  intro j hj hj'
  have h₃ : j*|τ| ≤ δ := by
    rcases lt_max_iff.mp hj' with h|h
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) (abs_nonneg τ)).trans h₁
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) (abs_nonneg τ)).trans h₂
  have ha : |(j:ℝ)-n| ≤ |(m:ℝ)-n| := by
    rcases le_total m n with h|h
    · rw [min_eq_left h] at hj
      rw [max_eq_right h] at hj'
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hj'.le)),
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
      gcongr
    rw [min_eq_right h] at hj
    rw [max_eq_left h] at hj'
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    gcongr
  have hp := hb (mul_ne_zero ht c.width.ne') (by positivity) (hs j) (hs n)
    (hm ht j h₃) (hm ht n h₂) (hd ht h₃ h₂) x
  rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_smul,
    show u j + τ • r j - ((j*τ) • r n + τ • r n) - (u j-(j*τ) • r n) = τ • (r j-r n)
      by rw [smul_sub]; abel,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact hp.trans (by gcongr)

end
end Tidal.March
