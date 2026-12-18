import Tidal.Deviation.Sampling

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Arbitrary increasing matchings of two strings of the same length.
A matching is specified by the two sets of retained indices. -/

def indices (N : ℕ) (s : Finset ℕ) (i : ℕ) :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else N + (i-s.card)

def keep (η : ℝ) (N : ℕ) := (Finset.range N).powerset.filter fun s =>
  (N:ℝ)-s.card ≤ η*N

def matched (F : Pair → ℝ) (p : Pair) (N : ℕ) (s t : Finset ℕ) :=
  total F (indices N s) (indices N t) p s.card

def corrupt (F : Pair → ℝ) (δ η : ℝ) (N : ℕ) :=
  {p | ∃ s ∈ keep η N, ∃ t ∈ keep η N, s.card = t.card ∧ δ*s.card < |matched F p N s t|}

variable {F : Pair → ℝ} {N L : ℕ} {s t : Finset ℕ} {η δ a : ℝ}

theorem inc (h : s ⊆ Finset.range N) : StrictMono (indices N s) := by
  intro i j hij
  unfold indices
  split
  next hi =>
    split
    next hj => exact (s.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin s.card) < ⟨j,hj⟩ from hij)
    have hu := Finset.mem_range.mp (h (s.orderEmbOfFin_mem rfl ⟨i,hi⟩))
    exact hu.trans_le (Nat.le_add_right ..)
  next hi =>
    rw [dif_neg (by omega)]
    omega

theorem last_offset (N : ℕ) (s : Finset ℕ) :
    offset (indices N s) s.card = N-(s.card:ℝ) := by simp [offset,indices]

theorem kept : s ∈ keep η N ↔ s ⊆ Finset.range N ∧ (N:ℝ)-s.card ≤ η*N := by
  simp [keep]

theorem kept_le (hs : s ∈ keep η N) : s.card ≤ N := by
  simpa using Finset.card_le_card (kept.mp hs).1

/-- The exponential cost of enumerating the two subsequences can be
made arbitrarily small, without asymptotics for factorials. -/
theorem count (ha : 0 < a) :
    ∃ η > 0, ∀ N : ℕ, ((keep η N).card:ℝ) ≤ exp (a*N) := by
  let b := 2/a
  have hb : 0 < b := by unfold b; positivity
  let η := a/(2*b)
  refine ⟨η,by unfold η; positivity,fun N => ?_⟩
  let z := exp (-b)
  have hz : 0 < z := exp_pos _
  have h1 : z ≤ a/2 := by
    unfold z
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have he : a*b = 2 := by unfold b; field_simp
    linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp b) ha.le,ha]
  have h2 (s : Finset ℕ) (hs : s ∈ keep η N) : exp (-(a/2)*N) ≤ z^(N-s.card) := by
    rw [show z = exp (-b) from rfl,← exp_nat_mul,exp_le_exp,Nat.cast_sub (kept_le hs)]
    have he : b*η = a/2 := by unfold η; field_simp
    linarith only [mul_le_mul_of_nonneg_left (kept.mp hs).2 hb.le,
      congrArg (fun v => v*(N:ℝ)) he]
  have h3 : (∑ s ∈ (Finset.range N).powerset, z^(N-s.card)) = (1+z)^N := by
    simpa using Finset.sum_pow_mul_eq_add_pow (1:ℝ) z (Finset.range N)
  apply le_of_mul_le_mul_right _ (exp_pos (-(a/2)*N))
  calc
    _ = ∑ _ ∈ keep η N, exp (-(a/2)*N) := by simp
    _ ≤ ∑ s ∈ keep η N, z^(N-s.card) := Finset.sum_le_sum h2
    _ ≤ ∑ s ∈ (Finset.range N).powerset, z^(N-s.card) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun _ _ _ => by positivity)
    _ = (1+z)^N := h3
    _ ≤ exp (a/2)^N := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (a/2)]) _
    _ = _ := by rw [← exp_nat_mul,← exp_add]; congr 1; ring

theorem Test.all_matchings (h : Test F) (hd : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ᶠ N in atTop, area (corrupt F δ η N) ≤ ENNReal.ofReal (exp (-c*N)) := by
  obtain ⟨L,hL,hf⟩ := h.fixed (by positivity : 0 < δ/4)
  let c : ℝ := 1/(8*L)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨σ,hσ,hcount⟩ := count hc
  let η := min σ (min (1/2) (δ/(16*L)))
  have ht : η ≤ σ := min_le_left ..
  obtain ⟨ht',ht''⟩ := le_min_iff.mp (min_le_right σ (min (1/2) (δ/(16*L))))
  refine ⟨η,by unfold η; positivity,c,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*(L:ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*L/δ))] with N hn hn'
  let P := keep η N ×ˢ keep η N
  let U := fun w : Finset ℕ × Finset ℕ =>
    {p | w.1.card = w.2.card ∧ δ*w.1.card < |matched F p N w.1 w.2|}
  have bound (w : Finset ℕ × Finset ℕ) (hw : w ∈ P) :
      area (U w) ≤ ENNReal.ofReal (exp (-3*c*N)) := by
    obtain ⟨s,t⟩ := w
    obtain ⟨hs,hg⟩ := Finset.mem_product.mp hw
    obtain ⟨hs1,hs2⟩ := kept.mp hs
    have hu : (N:ℝ)/2 ≤ s.card := by
      linarith only [hs2,mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg N)]
    have hv : L*(2*((N:ℝ)-s.card)+1) ≤ (δ/2)*s.card := by
      have hj := (le_div_iff₀ (by positivity : (0:ℝ)<16*L)).mp ht''
      linarith only [mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg L),
        mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg N),
        mul_le_mul_of_nonneg_left hu hd.le,(div_le_iff₀ hd).mp hn']
    refine le_trans ?_ ((hf _ _ (inc hs1) (inc (kept.mp hg).1) s.card).trans
      (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
    · apply measure_mono
      rintro p ⟨he,hp⟩
      change s.card = t.card at he
      have he' : offset (indices N t) s.card = N-(s.card:ℝ) := by rw [he,last_offset]
      refine lt_of_le_of_lt ?_ hp
      rw [last_offset,he']
      linarith only [hv]
    unfold c
    field_simp
    linarith
  have h0 : corrupt F δ η N ⊆ ⋃ w ∈ P, U w := by
    rintro p ⟨s,hs,t,hh,he,hp⟩
    exact mem_iUnion.mpr ⟨(s,t),mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hs,hh⟩,he,hp⟩⟩
  have h1 : ((keep η N).card:ℝ) ≤ exp (c*N) := by
    refine le_trans ?_ (hcount N)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro s hs
    obtain ⟨hu,hv⟩ := kept.mp hs
    exact kept.mpr ⟨hu,hv.trans (mul_le_mul_of_nonneg_right ht (by positivity))⟩
  refine ((measure_mono h0).trans (measure_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum bound).trans ?_)
  unfold P
  rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),Nat.cast_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ exp (c*N)*exp (c*N)*exp (-3*c*N) := by gcongr
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem bc {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : ℕ → Set X} {u : ℕ → ℝ} (hs : Summable u)
    (h : ∀ᶠ n in atTop, μ (E n) ≤ ENNReal.ofReal (u n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  have ht : Summable (fun n => (μ (E n)).toReal) := by
    apply Summable.of_norm_bounded_eventually hs.abs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hn.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))).trans_eq
      (ENNReal.toReal_ofReal (abs_nonneg _))
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) ht
  simp only [ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
  exact ae_eventually_notMem (he ▸ ENNReal.ofReal_ne_top)

theorem exp_summable (ha : 0 < a) : Summable fun n : ℕ => exp (-a*n) := by
  simpa only [← exp_nat_mul,mul_comm] using summable_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))

structure Matching (s t : ℕ → Finset ℕ) : Prop where
  left : ∀ N, s N ⊆ Finset.range N
  right : ∀ N, t N ⊆ Finset.range N
  equi : ∀ N, (s N).card = (t N).card
  few : Tendsto (fun N : ℕ => ((N:ℝ)-(s N).card)/N) atTop (𝓝 0)

def Robust (F : Pair → ℝ) (p : Pair) :=
  ∀ s t, Matching s t →
    Tendsto (fun N => matched F p N (s N) (t N)/(s N).card) atTop (𝓝 0)

theorem Test.robust (h : Test F) : ∀ᵐ p ∂area, Robust F p := by
  have he (j : ℕ) : ∀ᵐ p ∂area, ∃ η > 0,
      ∀ᶠ N in atTop, p ∉ corrupt F (1/((j:ℝ)+1)) η N := by
    obtain ⟨η,hη,c,hc,hf⟩ := h.all_matchings (by positivity : 0 < 1/((j:ℝ)+1))
    filter_upwards [bc (exp_summable hc) hf] with p hp using ⟨η,hη,hp⟩
  filter_upwards [ae_all_iff.mpr he] with p hp s t hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  obtain ⟨η,hη,hg⟩ := hp j
  filter_upwards [hg,hs.few.eventually_lt_const hη,eventually_gt_atTop (0:ℕ)] with N hn hb hN
  have hu := ((div_lt_iff₀ (by positivity : (0:ℝ)<N)).mp hb).le
  have hv : |matched F p N (s N) (t N)| ≤ 1/((j:ℝ)+1)*(s N).card :=
    le_of_not_gt fun hh => hn ⟨_,kept.mpr ⟨hs.left N,hu⟩,_,
      kept.mpr ⟨hs.right N,by rw [← hs.equi N]; exact hu⟩,hs.equi N,hh⟩
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (s N).card by positivity)]
  by_cases hh : (s N).card = 0
  · simpa [hh] using hε
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < (s N).card)).mpr hv).trans_lt hj

end
end Tidal.Deviation
