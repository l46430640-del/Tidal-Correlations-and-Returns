import Tidal.Ranks.Resolution

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Uniformity over deletions and over all observed phase sequences
asymptotic to the two true phases. -/

def Follows (x : ℝ) (X : ℕ → ℝ) := Tendsto (fun i => X i - gaussMap^[i] x) atTop (𝓝 0)

def sample (k : ℕ) (X Y : ℕ → ℝ) (s t : ℕ → Finset ℕ) (N i : ℕ) : Window k :=
  fun j => (X (indices N (s N) (i+j)),Y (indices N (t N) (i+j)))

def average {k : ℕ} (F : Window k → ℝ) (X Y : ℕ → ℝ) (s t : ℕ → Finset ℕ) (N : ℕ) :=
  (∑ i ∈ Finset.range (s N).card, F (sample k X Y s t N i))/(s N).card

variable {p : Pair} {x : ℝ} {X Y : ℕ → ℝ} {s t : ℕ → Finset ℕ}
  {k : ℕ} {F : Window k → ℝ} {C : ℝ}

theorem exact_phase (x : ℝ) : Follows x fun j => gaussMap^[j] x := by
  simp [Follows]

theorem number (hs : Matching s t) : Tendsto (fun n => ((s n).card:ℝ)) atTop atTop := by
  have h := (hs.few.const_sub 1).pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h0 : (n:ℝ) ≠ 0 := by positivity
  rw [one_sub_div h0,sub_sub_cancel,div_mul_cancel₀ _ h0]

theorem Follows.near (hx : Follows x X) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ N u, u ⊆ Finset.range N → ∀ j : ℕ,
      dist (X (indices N u (i+j))) (gaussMap^[indices N u (i+j)] x) < δ := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx δ hd)
  filter_upwards [eventually_ge_atTop m] with i hi N u hu j
  have he := hm _ (hi.trans ((Nat.le_add_right i j).trans ((inc hu).id_le (i+j))))
  rwa [Real.dist_eq,sub_zero,← Real.dist_eq] at he

theorem late (hp : Valid p) (hx : Follows p.1 X) (hy : Follows p.2 Y) (hs : Matching s t)
    (hf : ∀ z, |F z| ≤ C) (r : ℕ) :
    ∀ᶠ i in atTop, ∀ N, F (sample k X Y s t N i) ≤
      upper F C (survivors (grid k r) p s t N i) := by
  filter_upwards [hx.near (width_pos r),hy.near (width_pos r)] with i h1 h2 N
  let w : Window k := fun j => moves (indices N (s N) (i+j)) (indices N (t N) (i+j)) p
  apply majorize (x := w) hf (fun _ => at_moves hp ..)
  apply (dist_pi_lt_iff (width_pos r)).mpr
  intro j
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨h1 _ _ (hs.left N) j,h2 _ _ (hs.right N) j⟩

theorem finite_cost {f g : ℕ → ℝ} {m : ℕ} (hh : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) (hg : ∀ i, |g i| ≤ C) (hm : ∀ i ≥ m, f i ≤ g i) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) ≤ (∑ i ∈ Finset.range n, g i) + m*(2*C) := by
  let z := fun i : ℕ => if i < m then 2*C else 0
  have hu : (∑ i ∈ Finset.range n, z i) ≤ (m:ℝ)*(2*C) := by
    unfold z
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have he : (Finset.range n).filter (fun i => i < m) ⊆ Finset.range m :=
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    have hv := Finset.card_le_card he
    rw [Finset.card_range] at hv
    gcongr
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold z
  split
  · linarith [(abs_le.mp (hf i)).2,(abs_le.mp (hg i)).1]
  next h => rw [add_zero]; exact hm _ (le_of_not_gt h)

abbrev Alignment := ℕ → Finset ℕ
structure Along (p : Pair) (μ : Measure Pair) (s t : Alignment) : Prop where
  valid : Valid p
  ae : ∀ᵐ q ∂μ, Valid q
  matching : Matching s t
  laws : ∀ k r, ∀ (F : Grid k r → ℝ) (C : ℝ), (∀ z, |F z| ≤ C) →
    Tendsto (fun N => (∑ i ∈ Finset.range (s N).card,
      F (survivors (grid k r) p s t N i))/(s N).card)
      atTop (𝓝 (∫ q, F (readout (grid k r) q) ∂μ))

theorem Resolved.along (hp : Resolved p) (hs : Matching s t) : Along p invariant s t :=
  ⟨hp.valid,valid_inv,hs,fun k r => hp.laws k r s t hs⟩

variable {μ : Measure Pair} [IsProbabilityMeasure μ]

theorem Along.upper_limit (hp : Along p μ s t) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    (hf : ∀ z, |F z| ≤ C) (hc : ∀ᵐ q ∂μ, ContinuousAt F (ideal k q))
    {b : ℝ} (hb : (∫ q, F (ideal k q) ∂μ) < b) :
    ∀ᶠ N in atTop, average F X Y s t N < b := by
  obtain ⟨r,hr⟩ := ((upper_law hp.ae hf hc).eventually_lt_const hb).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp (late hp.valid hx hy hp.matching hf r)
  have ht := (hp.laws k r (upper F C) C (bounded hf)).add
    ((number hp.matching).const_div_atTop (m*(2*C)))
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const hr] with n hn
  rw [← add_div] at hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (finite_cost
    ((abs_nonneg _).trans (hf 0)) (fun _ => hf _) (fun _ => bounded hf _)
    (fun _ hi => hm _ hi n) _) (Nat.cast_nonneg _)) hn

theorem Along.limit (hp : Along p μ s t) (hx : Follows p.1 X) (hy : Follows p.2 Y)
    (hf : ∀ z, |F z| ≤ C)
    (hc : ∀ᵐ q ∂μ, ContinuousAt F (ideal k q)) :
    Tendsto (average F X Y s t) atTop (𝓝 (∫ q, F (ideal k q) ∂μ)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun _ => hp.upper_limit hx hy hf hc⟩
  have he : ∀ z, |(-F) z| ≤ C := by simpa using hf
  have h := hp.upper_limit hx hy he (hc.mono fun _ h => h.neg) (b := -b)
    (by simp only [Pi.neg_apply,integral_neg,neg_lt_neg_iff,hb])
  simpa only [average,Pi.neg_apply,Finset.sum_neg_distrib,neg_div,neg_lt_neg_iff] using h

def mirror (p : Pair) : Pair := (p.1,p.1)
theorem mirror_meas : Measurable mirror := measurable_fst.prodMk measurable_fst
def diagonal := invariant.map mirror
instance : IsProbabilityMeasure diagonal := Measure.isProbabilityMeasure_map mirror_meas.aemeasurable

theorem diagonal_valid : ∀ᵐ p ∂diagonal, Valid p :=
  ae_map_iff mirror_meas.aemeasurable (by
    have h : MeasurableSet {x | Point x} := by
      exact measurableSet_Ioo.inter (show MeasurableSet {x : ℝ | Irrational x} from
        (Set.countable_range (Rat.cast : ℚ → ℝ)).measurableSet.compl)
    exact (h.preimage measurable_fst).inter (h.preimage measurable_snd)
    ) |>.mpr (valid_inv.mono fun _ hp => ⟨hp.1,hp.1⟩)

theorem Resolved.diag (hp : Resolved p) (hs : Matching s s) :
    Along (mirror p) diagonal s s := by
  refine ⟨⟨hp.valid.1,hp.valid.1⟩,diagonal_valid,hs,?_⟩
  intro k r F C hf
  let g : Grid k r → Grid k r := fun z i j => ((z i j).1,(z i j).1)
  have hu : AEStronglyMeasurable (fun q => F (readout (grid k r) q)) diagonal :=
    ((measurable_of_countable F).comp (label k r).meas).aestronglyMeasurable
  rw [diagonal,integral_map mirror_meas.aemeasurable hu]
  exact hp.laws k r s s hs (fun z => F (g z)) C (fun _ => hf _)

end
end Tidal.Ranks
