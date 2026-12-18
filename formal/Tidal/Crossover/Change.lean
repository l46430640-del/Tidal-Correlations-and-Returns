import Tidal.Crossover.Envelope

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {δ x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {a i r : ℕ} {F : Word r → ℝ}

variable {y : ℝ}

def duplicate (w : Word r) : Word r := fun i => ((w i).1,(w i).1)

theorem under {s : Finset ℕ} {N i : ℕ} (hs : s ⊆ Finset.range N) (hi : i < s.card) :
    indices N s i + s.card ≤ N+i := by
  have h := offset_mono (inc hs) hi.le
  rw [last_offset,offset] at h
  exact_mod_cast (show (indices N s i:ℝ)+s.card ≤ N+(i:ℝ) by linarith only [h])

theorem shared (hx : Point x) (hy : Point y) (ha : Agree a x y) (hb : Bits x y (a+1))
    (u : Trial) (hu : u.p = (x,y)) (he : u.s = u.t) (hi : i < u.starts r)
    (ht : u.N ≤ a ∨ i + (u.N-u.starts r) < a) :
    duplicate (labels u (record r) i) = labels u (record r) i := by
  funext j
  have hj := j.isLt
  have hm := (Finset.card_le_card u.left).trans_eq (Finset.card_range _)
  unfold Trial.starts at hi ht
  have hn : i+j.val < u.s.card := by omega
  have hl := under u.left hn
  have hq : indices u.N u.s (i+j.val) < a := by omega
  simp only [duplicate,labels,record,listed,hu,← he,moves,Prod.map_apply,token]
  have hk : digit (gaussMap^[indices u.N u.s (i+j.val)] x) 0 =
      digit (gaussMap^[indices u.N u.s (i+j.val)] y) 0 := by
    simp only [digit,Function.iterate_zero_apply]
    change digit x _ = digit y _
    rw [← hx.nat_digit,← hy.nat_digit,ha _ hq]
  rw [hk,hb _ (Nat.lt_succ_of_lt hq)]

theorem cut_sum {m n k : ℕ} {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 2)
    (hg : ∀ i < m, i+n < k → f i = 0) :
    |∑ i ∈ Finset.range (min k m), f i| ≤ 2*(n:ℝ) := by
  let a := min k m-n
  let b := min k m-a
  have he : a+b = min k m := by unfold a b; omega
  have hh : (∑ i ∈ Finset.range a, f i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hu := Finset.mem_range.mp hi
      unfold a at hu
      exact hg i (by omega) (by omega)
  rw [← he,Finset.sum_range_add,hh,zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hf _)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold b a; omega)) zero_le_two

theorem prior_copy (hx : Point x) (hy : Point y) (ha : Agree a x y) (hb : Bits x y (a+1))
    (u : Trial) (hu : u.p = (x,y)) (he : u.s = u.t) (hf : ∀ w, |F w| ≤ 1)
    (hd : 0 < δ) (hs : δ ≤ 1/4) (hv : r ≤ δ*a) (hh : u.holes ≤ δ*u.N) :
    |prior u a F-prior u a (F ∘ duplicate)| ≤ 8*δ := by
  rw [prior,prior,← sub_div,← Finset.sum_sub_distrib]
  simp only [Function.comp_apply]
  rcases le_or_gt u.N a with h|h
  · rw [Finset.sum_eq_zero (fun i hi => ?_),zero_div,abs_zero]
    · positivity
    rw [shared hx hy ha hb u hu he (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right ..))
      (.inl h),sub_self]
  have hi := (Finset.card_le_card u.left).trans_eq (Finset.card_range _)
  have hl := starts_loss u h.le hd hv hh
  have hp : 0 < (u.N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt h)
  have hm : (u.N:ℝ) ≤ 2*u.starts r := by
    linarith only [hl,mul_le_mul_of_nonneg_right hs hp.le]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (u.starts r)),
    div_le_iff₀ (by linarith only [hp,hm] : 0 < (u.starts r:ℝ))]
  refine (cut_sum (n := u.N-u.starts r) ?_ ?_).trans ?_
  · intro i
    exact (abs_sub ..).trans ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))
  · intro i hi ht
    rw [shared hx hy ha hb u hu he hi (.inr ht),sub_self]
  rw [Nat.cast_sub ((show u.starts r ≤ u.s.card from Nat.sub_le ..).trans hi)]
  linarith only [hl,mul_le_mul_of_nonneg_left hm hd.le]

/-- For synchronized omissions, the change of every word frequency
is the same interpolation, even for a bounded record. The unperturbed
frequency on the same retained indices supplies its own baseline. -/
theorem Track.change (h : Track x Y D) (hy : ∀ ε ∈ D, Point (Y ε))
    (r : ℕ) (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ u : Trial,
      u.p = (x,Y ε) → u.s = u.t → 0 < u.N → u.holes ≤ η*u.N →
      ∀ F : Word r → ℝ, (∀ w, |F w| ≤ 1) →
        |payoff u F-payoff u (F ∘ duplicate)-
          2*ramp (horizon ε) u.N*(product F-product (F ∘ duplicate))| ≤ δ := by
  let d := min (δ/10) (1/4)
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨η,hη,hf⟩ := h.profile r hp
  have hl := (depth_top x).mono_left (nhdsWithin_mono 0 h.positive)
  refine ⟨min η d,by positivity,?_⟩
  filter_upwards [hf,h.common,self_mem_nhdsWithin,
    (tendsto_natCast_atTop_atTop.comp hl).eventually (eventually_ge_atTop (r/d))]
    with ε he hc hε hh u hu hs hn hm F hF
  have hv : (r:ℝ) ≤ d*depth x ε := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hh
  have hx := he u hu hn (hm.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  have hw := prior_copy h.base.typical.1 (hy ε hε) hc.1 hc.2 u hu hs hF hp
    (min_le_right ..) hv (hm.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)))
  have hb := abs_le.mp (hx F hF)
  have hr := abs_le.mp (hx (F ∘ duplicate) fun w => hF _)
  have hh : d ≤ δ/10 := min_le_left ..
  rw [abs_le]
  constructor <;> linarith only [hb,hr,abs_le.mp hw,hh]

end
end Tidal.Crossover
