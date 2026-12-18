import Tidal.Crossover.Fair

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Conditional deviations at one fixed base point. Only one cylinder
per depth will be needed on the physical fiber. -/

variable {η B : ℝ} {k j : ℕ} {p : Pair}

def exceptional (j : ℕ) (η B : ℝ) (k : ℕ) :=
  ⋃ i, rejected j η (span B k+i)

theorem exceptional_meas (j : ℕ) (η B : ℝ) (k : ℕ) : MeasurableSet (exceptional j η B k) :=
  MeasurableSet.iUnion fun _ => measurableSet_toMeasurable ..

theorem not_exceptional (h : p ∉ exceptional j η B k) (u : Trial) (hn : span B k ≤ u.N)
    (hp : u.p = p) (hh : u.holes ≤ η*u.N) : Fair j u := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hn
  apply by_contra
  intro he
  refine h (mem_iUnion.mpr ⟨i,subset_toMeasurable area _ ?_⟩)
  exact ⟨u,hp,hi,hi ▸ hh,he⟩

theorem span_top (hB : 0 < B) : Tendsto (span B) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [((tendsto_log_atTop.comp size_top).const_mul_atTop hB).eventually
    (eventually_ge_atTop (n:ℝ))] with k hk
  exact Nat.cast_le (α := ℝ) |>.mp (hk.trans (Nat.le_ceil _))

theorem area_estimate (j : ℕ) :
    ∃ η > 0, ∃ B > 0, ∀ᶠ k in atTop, area (exceptional j η B k) ≤ ENNReal.ofReal (1/size k^18) := by
  obtain ⟨η,hη,c,hc,h⟩ := fair_rate j
  let B := 19/c
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let S := ∑' i : ℕ, exp (-c*i)
  refine ⟨η,hη,B,hB,?_⟩
  filter_upwards [(span_top hB).eventually (eventually_ge_atTop N),
    size_top.eventually (eventually_ge_atTop S)] with k hk hs
  have hp := size_pos k
  have he : exp (-c*span B k) ≤ 1/size k^19 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,one_div,log_inv,log_pow]
    push_cast
    have ht := (span_bounds hB.le k).1
    unfold B at ht
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at ht
    linarith
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun i =>
    hN _ (hk.trans (Nat.le_add_right _ i)))).trans ?_)
  simp only [Nat.cast_add,mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
      (fun i => (exp_pos _).le) (exp_summable hc)]
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1/size k^19)*size k := mul_le_mul he hs (tsum_nonneg fun _ => (exp_pos _).le) (by positivity)
    _ = _ := by field_simp

structure Schedule (U : ℕ → Set Pair) : Prop where
  meas : ∀ k, MeasurableSet (U k)
  bound : ∀ k, area (U k) ≤ ENNReal.ofReal (1/size k^17)
  tests : ∀ j, ∃ η > 0, ∃ B > 0, ∀ᶠ k in atTop, exceptional j η B k ⊆ U k

theorem schedule : ∃ U, Schedule U := by
  have h (j : ℕ) : ∃ η > 0, ∃ B > 0, ∃ N : ℕ, ∀ k ≥ N,
      area (exceptional j η B k) ≤ ENNReal.ofReal (1/size k^18) := by
    obtain ⟨η,hη,B,hB,hk⟩ := area_estimate j
    exact ⟨η,hη,B,hB,eventually_atTop.mp hk⟩
  choose η hη B hB N hN using h
  let I := fun k => (Finset.range k).filter (fun j => N j ≤ k)
  let U := fun k => ⋃ j ∈ I k, exceptional j (η j) (B j) k
  refine ⟨U,fun k => MeasurableSet.biUnion (I k).countable_toSet fun j _ =>
    exceptional_meas ..,?_,?_⟩
  · intro k
    have hp := size_pos k
    have hc : ((I k).card:ℝ) ≤ size k := by
      have hlt : (I k).card ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      unfold size
      exact (Nat.cast_le.mpr hlt).trans (by linarith)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun j hj =>
      hN j k (Finset.mem_filter.mp hj).2)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/size k^18)).trans_eq ?_
    field_simp
  intro j
  refine ⟨η j,hη j,B j,hB j,?_⟩
  filter_upwards [eventually_ge_atTop (N j),eventually_gt_atTop j] with k hk hj
  exact fun _ hp => mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hk⟩,hp⟩

def slice (U : ℕ → Set Pair) (k : ℕ) (x : ℝ) := Prod.mk (gaussMap^[k] x) ⁻¹' U k

theorem Schedule.slices {U : ℕ → Set Pair} (h : Schedule U) :
    ∀ᵐ x ∂phase, ∀ᶠ k in atTop, phase (slice U k x) ≤ ENNReal.ofReal (1/size k^14) := by
  let t := fun k => ENNReal.ofReal (1/size k^14)
  let A := fun k => {x | t k ≤ phase (Prod.mk x ⁻¹' U k)}
  have hm (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left (h.meas k))
  have he (k : ℕ) : phase (A k) ≤ ENNReal.ofReal (1/size k^3) := by
    have hp := size_pos k
    have hl : 0 < t k := ENNReal.ofReal_pos.mpr (by positivity)
    apply (ENNReal.mul_le_mul_iff_right hl.ne' ENNReal.ofReal_ne_top).mp
    have hi := h.bound k
    rw [Measure.prod_apply (h.meas k)] at hi
    refine (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left (h.meas k)) (t k)).trans
      (hi.trans_eq ?_)
    unfold t
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hb (k : ℕ) : gaussMeasure (gaussMap^[k] ⁻¹' A k) ≤ ENNReal.ofReal (2*(1/size k^3)) := by
    rw [(measurePreserving_gaussMap.iterate _).measure_preimage (hm k).nullMeasurableSet]
    refine (equivalent.2 _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (he k) _
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [bc ((inverse_powers (p := 3) (by decide)).mul_left 2)
    (Eventually.of_forall hb)] with x hx
  exact hx.mono fun _ hn => (lt_of_not_ge hn).le

end
end Tidal.Crossover
