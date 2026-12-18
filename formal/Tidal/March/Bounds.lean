import Tidal.March.Stencil

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! The size of the common interval depends on the first derivative
only. After that the growth estimates for every higher order are linear. -/

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι}
  {k j : ℕ} {B M h L τ R : ℝ}

theorem CBound.down (hf : CBound k f B) (hj : j ≤ k) : CBound j f B :=
  fun i hi => hf i (hi.trans hj)

theorem CBound.head (hf : CBound k f B) (x : ℝ) : ‖f x‖ ≤ B := by
  simpa using hf 0 (Nat.zero_le _) x

theorem base (E : Law ι) (hB : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {f : Row ι} {h : ℝ}, ContDiff ℝ ∞ f → CBound 1 f B →
      h ≠ 0 → ∀ i ≤ 1, ∀ x, ‖remainder E h f i x‖ ≤ K := by
  obtain ⟨C,hC,h₀⟩ := outer E.force 0 hB
  obtain ⟨D,hD,h₁⟩ := outer E.force 1 hB
  obtain ⟨G,hG,h₂⟩ := outer E.velocity 1 hB
  have hbp : 0 < B := by linarith
  refine ⟨max C (D+G*B),hC.trans (le_max_left _ _),fun {f h} hf hb hh i hi x => ?_⟩
  interval_cases i
  · rw [remainder,Finset.range_zero,Finset.sum_empty,sub_zero]
    exact (h₀ hf (hb.down (by decide)) x).trans (le_max_left _ _)
  · simp only [remainder,Finset.sum_range_one,term,Nat.zero_add,Nat.choose_self,
      Nat.cast_one,one_mul,Nat.sub_self]
    apply le_trans _ (le_max_right _ _)
    apply (norm_sub_le _ _).trans
    exact add_le_add (h₁ hf hb x) ((norm_mul_le _ _).trans
      (mul_le_mul (h₂ hf hb x) (center_bound hf (k := 0) (hb _ le_rfl) x hh)
        (norm_nonneg _) (by linarith)))

theorem part (E : Law ι) (hB : 1 ≤ B) (hk : 0 < k) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Row ι} {M h : ℝ}, ContDiff ℝ ∞ f → CBound k f B →
      B ≤ M → (∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ M) → h ≠ 0 →
      j < k+1 → ∀ x, ‖term E h f (k+1) x j‖ ≤ K*M := by
  have hp : 0 ≤ B := by linarith
  let a := ((k+1).choose (j+1) : Vec ι)
  by_cases hj : j = k
  · subst j
    obtain ⟨C,hC,ht⟩ := linear E.velocity k hB
    have hc : 0 ≤ C := by linarith
    refine ⟨‖a‖*C*B,by positivity,fun {f M h} hf hb hm hd hh _ x => ?_⟩
    rw [term,Nat.sub_self]
    apply (norm_mul_le _ _).trans
    rw [show ‖a‖*C*B*M = ‖a‖*(C*M)*B by ring]
    exact mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (ht hf hb hm hd x) (norm_nonneg _)))
      (center_bound hf (k := 0) (hb _ hk) x hh) (norm_nonneg _) (by
        have : 0 ≤ M := hp.trans hm
        positivity)
  · obtain ⟨C,hC,ht⟩ := outer E.velocity (j+1) hB
    have hc : 0 ≤ C := by linarith
    refine ⟨‖a‖*C,by positivity,fun {f M h} hf hb hm hd hh hj' x => ?_⟩
    have he (y) : ‖iteratedDeriv (k+1-(j+1)+1) f y‖ ≤ M := by
      by_cases h : j = 0
      · subst j
        simpa using hd y
      exact (hb _ (by omega) y).trans hm
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (ht hf (hb.down (by omega)) x) (norm_nonneg _)))
      (center_bound hf he x hh) (norm_nonneg _) (by positivity))

theorem higher (E : Law ι) (hB : 1 ≤ B) (hk : 0 < k) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {f : Row ι} {M h : ℝ}, ContDiff ℝ ∞ f → CBound k f B →
      B ≤ M → (∀ x, ‖iteratedDeriv (k+1) f x‖ ≤ M) → h ≠ 0 →
      ∀ x, ‖remainder E h f (k+1) x‖ ≤ K*M := by
  obtain ⟨C,hC,ht⟩ := linear E.force k hB
  choose a ha hu using part E hB hk
  refine ⟨C+∑ i ∈ Finset.range (k+1), a i,hC.trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => ha i)),fun {f M h} hf hb hm hd hh x => ?_⟩
  rw [remainder,add_mul,Finset.sum_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ht hf hb hm hd x)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      hu i hf hb hm hd hh (Finset.mem_range.mp hi) x)))

def rows (E : Law ι) (L τ : ℝ) (f : Row ι) : ℕ → Row ι
  | 0 => f
  | n+1 => update E L τ (rows E L τ f n)

theorem rows_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (rows E L τ f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact update_smooth ih _ _ _

theorem rows_period {P : ℝ} (hp : Function.Periodic f P) (n : ℕ) :
    Function.Periodic (rows E L τ f n) P := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro x
    simp only [rows,update,rate,center,bias,sec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Pi.mul_apply,Function.comp_apply,add_right_comm x P,ih _]

structure Courant (E : Law ι) (B L δ : ℝ) : Prop where
  width : 0 < L
  time : 0 < δ
  velocity : ∀ p, ‖p‖ ≤ B+1 → ‖E.V p‖ ≤ L
  first : ∀ {f : Row ι} {τ : ℝ}, ContDiff ℝ ∞ f → CBound 1 f B → τ ≠ 0 →
    ∀ n : ℕ, n*|τ| ≤ δ → CBound 1 (rows E L τ f n) (B+1)

theorem courant (E : Law ι) (hB : 1 ≤ B) : ∃ L δ, Courant E B L δ := by
  obtain ⟨L,hL,hv⟩ := ball_bound E.velocity.continuous (B+1)
  obtain ⟨K,hK,hb⟩ := base E (show 1 ≤ B+1 by linarith)
  have hl : 0 < L := by linarith
  have hk : 0 < K := by linarith
  refine ⟨L,1/K,hl,by positivity,hv,fun {f τ} hf h₀ ht n hn => ?_⟩
  have aux (m : ℕ) (hm : m*|τ| ≤ 1/K) :
      CBound 1 (rows E L τ f m) (B+m*|τ| * K) := by
    induction m with
    | zero => simpa [rows]
    | succ m ih =>
      have hm' : m*|τ| ≤ 1/K := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ m)) (abs_nonneg τ)).trans hm
      have ha := ih hm'
      have hd : CBound 1 (rows E L τ f m) (B+1) :=
        fun i hi y => (ha i hi y).trans (add_le_add_right ((le_div_iff₀ hk).mp hm') _)
      intro i hi x
      have hs := rows_smooth (E := E) (L := L) (τ := τ) hf m
      rw [rows]
      apply (advance hs x hl ht (hv _ (hd.head x)) (by
        have : 0 ≤ B := by linarith
        positivity) (ha i hi) (hb hs hd (mul_ne_zero ht hl.ne') i hi x)).trans
      exact le_of_eq (by push_cast; ring)
  exact fun i hi y => (aux n hn i hi y).trans (add_le_add_right ((le_div_iff₀ hk).mp hn) _)

variable {P δ : ℝ}

theorem bounded (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f P) (hP : 0 < P)
    (k : ℕ) (B : ℝ) : ∃ M, B ≤ M ∧ ∀ x, ‖iteratedDeriv k f x‖ ≤ M := by
  have he : Function.Periodic (iteratedDeriv k f) P := by
    have hh := iteratedDeriv_comp_add_const k f P
    rw [show (fun x => f (x+P)) = f from funext hp] at hh
    exact fun x => congrFun hh.symm x
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := 0+P)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max B M,le_max_left _ _,fun x => ?_⟩
  obtain ⟨y,hy,hy'⟩ := he.exists_mem_Ico hP x 0
  rw [hy']
  exact (hM y (Ico_subset_Icc_self hy)).trans (le_max_right _ _)

structure Start (f : Row ι) (B P : ℝ) : Prop where
  period : 0 < P
  size : 1 ≤ B
  smooth : ContDiff ℝ ∞ f
  repeats : Function.Periodic f P
  small : CBound 1 f B

def Uniform (E : Law ι) (L δ : ℝ) (f : Row ι) (k : ℕ) (M : ℝ) :=
  ∀ {τ : ℝ}, τ ≠ 0 → ∀ n : ℕ, n*|τ| ≤ δ → CBound k (rows E L τ f n) M

theorem grow {D : ℝ} (c : Courant E B L δ) (s : Start f B P) (hk : 0 < k)
    (hD : 1 ≤ D) (hd : Uniform E L δ f k D) :
    ∃ M : ℝ, 1 ≤ M ∧ Uniform E L δ f (k+1) M := by
  obtain ⟨K,hK,hb⟩ := higher E hD hk
  obtain ⟨a,ha,h₀⟩ := bounded s.smooth s.repeats s.period (k+1) D
  have hk' : 0 ≤ K := by linarith
  have ha' : 0 ≤ a := by linarith
  let M (t : ℝ) := a*exp (t*K)
  have hM {t : ℝ} (ht : 0 ≤ t) : D ≤ M t :=
    ha.trans (le_mul_of_one_le_right ha' (one_le_exp (mul_nonneg ht hk')))
  refine ⟨M δ,hD.trans (hM c.time.le),fun {τ} ht n hn i hi x => ?_⟩
  by_cases he : i ≤ k
  · exact (hd ht n hn i he x).trans (hM c.time.le)
  rw [show i = k+1 by omega]
  have hem : M (n*|τ|) ≤ M δ := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hk')) ha'
  suffices ∀ x, ‖iteratedDeriv (k+1) (rows E L τ f n) x‖ ≤ M (n*|τ|) from (this x).trans hem
  clear hem x
  induction n with
  | zero => simpa [M,rows]
  | succ n ih =>
    have hn' : n*|τ| ≤ δ := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ n)) (abs_nonneg τ)).trans hn
    intro x
    have hu := rows_smooth (E := E) (L := L) (τ := τ) s.smooth n
    have hv := c.velocity _ ((c.first s.smooth s.small ht n hn').head x)
    have hm := hM (show 0 ≤ n*|τ| by positivity)
    have hr := hb hu (hd ht n hn') hm (ih hn') (mul_ne_zero ht c.width.ne') x
    rw [rows]
    apply (advance hu x c.width ht hv (by linarith) (ih hn') hr).trans
    calc
      _ = M (n*|τ|) * (|τ| * K + 1) := by ring
      _ ≤ M (n*|τ|) * exp (|τ| * K) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)
      _ = _ := by
        unfold M
        rw [mul_assoc,← exp_add]
        congr 2
        push_cast
        ring

theorem all_orders (c : Courant E B L δ) (s : Start f B P) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ Uniform E L δ f k M := by
  have h : ∀ l : ℕ, ∃ M : ℝ, 1 ≤ M ∧ Uniform E L δ f (l+1) M := by
    intro l
    induction l with
    | zero => exact ⟨B+1,by linarith [s.size],c.first s.smooth s.small⟩
    | succ l ih =>
      obtain ⟨D,hD,hd⟩ := ih
      exact grow c s (by omega) hD hd
  obtain ⟨M,hM,hm⟩ := h k
  exact ⟨M,hM,fun ht n hn => (hm ht n hn).down (by omega)⟩

end
end Tidal.March
