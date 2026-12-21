import Tidal.Assembly.PriceScale

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Balance (critical)
open Bell (price only current)

variable {δ d C σ c b α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {j R w : ℕ}

/-- The thresholds from a single tidal record determine the exact
range of two-site prices. Equality in the score test is allowed. -/
theorem Aligned.observedPrice (h : N.Aligned v) (hf : N.ForecastLaw)
    (l : S) (L : Logbook (u 0) C (Selection.record u l)) :
    let score := fun i => phase.real (Fresh.spell Balance.signature (2*i)) +
      phase.real (Fresh.spell Balance.signature (2*i+1))
    (∀ i : ℕ, 0 < i → ∃ F : ℕ → ℝ,
      (∀ m, Tendsto (Balance.samplePrice L m i) atTop (𝓝 (F m))) ∧
      Tendsto F atTop (𝓝 (score i))) ∧
    ∀ α ∈ Ioo (0:ℝ) (1/2), ∃ j, IsLeast {i : ℕ | 0 < i ∧ score i ≤ α} j ∧
      ∀ w : ℕ, N.ExactPrice w α (2*((w:ℝ)+j)) := by
  intro score
  have he (i : ℕ) (hi : 0 < i) : score i = critical i :=
    (Balance.signature_price hi).symm.trans (Balance.critical_eq hi).symm
  constructor
  · intro i hi
    rw [he i hi,Balance.critical_eq hi]
    exact h.measuredError l L hi
  intro α hα
  have hj := Balance.index_pos hα
  refine ⟨Balance.index α,⟨⟨hj,?_⟩,?_⟩,hf α hα⟩
  · rw [he _ hj,← Balance.index_le hα.1]
  rintro i ⟨hi,hp⟩
  exact (Balance.index_le hα.1).mpr ((he _ hi).symm.le.trans hp)

/-- A least tolerance, not only the value of an infimum. Applies
also to any intermediate instrument in the price comparison. -/
theorem ForecastLaw.least (h : N.ForecastLaw) (hR : 1 < R) (hj : 0 < j)
    (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)))
    {F : ℝ → Set ℝ} (hf : ∀ α ∈ Ioo (0:ℝ) (1/2), N.Prices R w α (F α)) :
    IsLeast {α : ℝ | 0 < α ∧ c ∈ F α} (Warning.error j) := by
  have hl := Balance.price_pos hj
  have hu : Warning.error j < 1/2 := by
    rw [← Balance.critical_eq hj]
    exact Balance.decreasing hj
  have he := h.minimum hR hj hc ⟨hl,hu⟩ (hf _ ⟨hl,hu⟩)
  refine ⟨⟨hl,he.mpr le_rfl⟩,?_⟩
  rintro α ⟨ha,hc'⟩
  by_cases ht : α < 1/2
  · exact (h.minimum hR hj hc ⟨ha,ht⟩ (hf _ ⟨ha,ht⟩)).mp hc'
  exact hu.le.trans (le_of_not_gt ht)

/-- The thresholds observed after long eras at a single site are
exactly the error floors of the two-site prediction experiments. -/
theorem Aligned.measuredMinimum (h : N.Aligned v) (he : N.Equivalent) (hf : N.ForecastLaw)
    (l : S) (L : Logbook (u 0) C (Selection.record u l)) (hj : 0 < j)
    (hR : 1 < R) (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1))) :
    ∃ F : ℕ → ℝ, (∀ m, Tendsto (Balance.samplePrice L m j) atTop (𝓝 (F m))) ∧
      Tendsto F atTop (𝓝 (Warning.error j)) ∧
      IsLeast {α : ℝ | 0 < α ∧ c ∈ N.independent R w α} (Warning.error j) ∧
      N.localError R w c = Warning.error j ∧ N.errorFloor R w c = Warning.error j ∧
      N.blindError R w c = Warning.error j ∧
      (∀ info, N.archiveError R w info c = Warning.error j) ∧
      ∀ (r : Rider (Data.first d)) (t : Rider (Data.second d)),
        IsLeast {α : ℝ | 0 < α ∧ c ∈ N.atPair R w r t α} (Warning.error j) := by
  obtain ⟨F,hF,ht⟩ := h.measuredError l L hj
  have hi (α : ℝ) (ha : α ∈ Ioo (0:ℝ) (1/2)) := instruments he hR ha.1.le w
  have hu := hf.least hR hj hc (F := N.independent R w) (fun α ha => (hi α ha).2.1)
  refine ⟨F,hF,ht,hu,hu.csInf_eq,?_,?_,fun info => ?_,fun r t => ?_⟩
  · exact (hf.least hR hj hc (F := N.feasible R w) (fun α ha => (hi α ha).1)).csInf_eq
  · exact (hf.least hR hj hc (F := N.blind R w) (fun α ha => (hi α ha).2.2.1)).csInf_eq
  · exact (hf.least hR hj hc (F := fun α => N.archived R w info α)
      (fun α ha => (hi α ha).2.2.2.1 info)).csInf_eq
  exact hf.least hR hj hc (F := fun α => N.atPair R w r t α) (fun α ha => (hi α ha).2.2.2.2 r t)

/-- Outer length on one-sided intervals in log expansion. -/
def upperDensity (A : Set ℝ) : ℝ :=
  limsup (fun r => volume.real (Ioo 0 r ∩ A)/r) (𝓝[>] (0:ℝ))

private theorem same_density {A D U : Set ℝ} (ha : 0 < α) (hd : D ⊆ A) (hu : A ⊆ U)
    (h₁ : ∀ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) α → ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal ((q:ℝ)*r) ≤ volume (Ioo 0 r ∩ D))
    (h₂ : ∀ β > α, ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Ioo 0 r ∩ U) ≤ ENNReal.ofReal (β*r)) :
    upperDensity A = α := by
  let f := fun r => volume.real (Ioo 0 r ∩ A)/r
  have hfin (r : ℝ) : volume (Ioo 0 r ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; finiteness) (measure_mono inter_subset_left)
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ f r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg measureReal_nonneg (show 0 < r from hr).le
  have he (β : ℝ) (hβ : α < β) : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ β := by
    filter_upwards [self_mem_nhdsWithin,h₂ β hβ] with r hr h
    have hp : 0 < r := hr
    have ht := (measure_mono (inter_subset_inter_right (Ioo 0 r) hu)).trans h
    have hh := (ENNReal.toReal_le_toReal (hfin r) ENNReal.ofReal_ne_top).mpr ht
    rw [ENNReal.toReal_ofReal (mul_pos (ha.trans hβ) hp).le] at hh
    exact (div_le_iff₀ hp).mpr hh
  have hi := (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
  have hj := isBoundedUnder_of_eventually_le (he _ (lt_add_one α))
  apply le_antisymm
  · refine (limsup_le_iff hi hj).mpr fun x hx => ?_
    obtain ⟨β,hβ,hβ'⟩ := exists_between hx
    exact (he β hβ).mono fun _ h => h.trans_lt hβ'
  refine (le_limsup_iff hi hj).mpr fun x hx => ?_
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt ha hx)
  obtain ⟨hp,hxq⟩ := max_lt_iff.mp hq
  refine ((h₁ q ⟨hp,hq'⟩).and_eventually self_mem_nhdsWithin).mono ?_
  rintro r ⟨hr,ht⟩
  have hs : 0 < r := ht
  have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hfin r)).mpr
    (hr.trans (measure_mono (inter_subset_inter_right (Ioo 0 r) hd)))
  rw [ENNReal.toReal_ofReal (mul_pos hp hs).le] at h
  exact hxq.trans_le ((le_div_iff₀ hs).mpr h)

/-- The same deterministic predictor reaches the exact upper density
at almost every base. It makes no difference whether failure requires
every launch to miss the deadline or just one to miss exact timing. -/
theorem Aligned.attainedDensity (h : N.Aligned v) (hu : N.Optimal) (hs : N.SharpLoss) :
    ∃ J, ∀ w j : ℕ, 0 < j → ∀ c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)),
      ∀ b : ℝ, ∀ R : ℕ, 1 < R → ∀ round : Bool,
      let p := price c b
      let P := only R round (Balance.rule j w J p)
      ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S,
        let D := N.defeated (fun _ => current R p P) w ⟨l,hl⟩
        let U := {ε | N.Punctual P R w p ⟨l,hl⟩ ε}ᶜ
        D ⊆ U ∧ ∀ A : Set ℝ, D ⊆ A → A ⊆ U → upperDensity A = Warning.error j := by
  obtain ⟨J,hJ⟩ := hu 0 1 one_pos
  refine ⟨J,fun w j hj c hc b R hR round => ?_⟩
  intro p P
  let Q := {q : ℚ // (q:ℝ) ∈ Ioo (0:ℝ) (Warning.error j)}
  have hl (q : Q) : N.Loss (fun _ => current R p P) w q.val := by
    have ht : (q.val:ℝ) ∈ Ioo (0:ℝ) (critical j) :=
      ⟨q.property.1,q.property.2.trans_eq (Balance.critical_eq hj).symm⟩
    exact ((hs R hR w j c hc.2 q.val ht).1 b).2 p (Eventually.of_forall fun _ => le_rfl) P
  filter_upwards [hJ w j hj c hc.1 b,ae_all_iff.mpr hl] with l hv hf
  obtain ⟨he,hb⟩ := hv
  refine ⟨he,?_⟩
  intro D U
  refine ⟨?_,fun A hd ha => ?_⟩
  · intro ε hd ha
    obtain ⟨r,t⟩ := h.centers
    let i : ℕ → Scan.Cut := fun _ => .late
    have ht := ha.2.2 0 r t (Axes.standard _) (Axes.standard _) i i
    exact hd.2.2 0 r t (Axes.standard _) (Axes.standard _) i i ⟨_,ht.1.le,ht.2⟩
  apply same_density (Balance.price_pos hj) hd (hu := ha)
  · exact fun q hq => (hf ⟨q,hq⟩).choose_spec
  intro β hβ
  filter_upwards [hb β hβ] with r hr
  refine le_trans (measure_mono ?_) hr
  exact fun ε hε => ⟨hε.1,fun hi => hε.2 (h.punctual hi hR round)⟩

end
end Tidal.Letter.Assembly
