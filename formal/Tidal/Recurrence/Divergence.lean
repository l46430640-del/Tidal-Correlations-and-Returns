import Tidal.Recurrence.Union

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! Zero-one law for arbitrary shrinking strips. The radii need not be
monotone. Discarding any finite number of tests leaves the same event. -/

variable {r : ℕ → ℝ}

def again (r : ℕ → ℝ) (n : ℕ) :=
  {p : Pair | ∃ᶠ i in atTop, moves i i p ∈ zone (r (i+n))}

theorem again_meas (r : ℕ → ℝ) (n : ℕ) : MeasurableSet (again r n) := by
  have he : again r n = ⋂ m, ⋃ i ≥ m, moves i i ⁻¹' zone (r (i+n)) := by
    ext p
    simp only [again,mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,mem_preimage,exists_prop]
  rw [he]
  exact MeasurableSet.iInter fun _ => .iUnion fun _ => .iUnion fun _ =>
    measurable_moves _ _ (zone_meas _)

theorem again_step (r : ℕ → ℝ) (n : ℕ) :
    Prod.map gaussMap gaussMap ⁻¹' again r (n+1) = again r n := by
  ext p
  change moves 1 1 p ∈ again r (n+1) ↔ _
  simp only [again,mem_ofPred_eq,frequently_atTop,moves_add]
  constructor
  · intro h m
    obtain ⟨i,hi,he⟩ := h m
    exact ⟨i+1,by omega,by rwa [show i+1+n = i+(n+1) by omega]⟩
  intro h m
  obtain ⟨i,hi,he⟩ := h (m+1)
  refine ⟨i-1,by omega,?_⟩
  rwa [show i-1+(n+1) = i+n by omega,show i-1+1 = i by omega]

theorem finite_sum (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/8)) (hz : invariant (again r 0) = 0) :
    Summable r := by
  let U (n : ℕ) := ⋃ i ≥ n, visits r i
  have hu : ∀ᵐ p ∂invariant, p ∉ again r 0 := ae_iff.mpr (by simpa)
  have hl : Tendsto (fun n => invariant.real (U n)) atTop (𝓝 0) := by
    apply vanish _ _ (fun _ => .iUnion fun _ => .iUnion fun _ => visits_meas _ _)
    filter_upwards [hu] with p hp
    have he : ∀ᶠ i in atTop, p ∉ visits r i := by
      simpa only [again,mem_ofPred_eq,Nat.add_zero,visits,mem_preimage,not_frequently] using hp
    obtain ⟨M,hM⟩ := eventually_atTop.1 he
    filter_upwards [eventually_ge_atTop M] with n hn hn'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn'
    obtain ⟨hk,hk'⟩ := mem_iUnion.mp hi
    exact hM _ (hn.trans hk) hk'
  obtain ⟨N,hN⟩ := (hl.eventually_le_const (by norm_num : (0:ℝ) < 1/4096)).exists
  apply (summable_nat_add_iff N).mp
  apply summable_of_sum_le (c := 8) (fun i => (hr _).1)
  intro s
  let F := s.image (· + N)
  have hf : (⋃ i ∈ F, visits r i) ⊆ U N := by
    apply iUnion₂_subset
    intro i hi
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
    exact fun _ hi => mem_iUnion.mpr ⟨m+N,mem_iUnion.mpr ⟨Nat.le_add_left _ _,hi⟩⟩
  have hb := (measureReal_mono hf (measure_ne_top invariant _)).trans hN
  have hc := (union_bound hr F).trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun i _ => (hr i).1) (by norm_num))))
  have h : ∑ i ∈ F, r i ≤ 8 := by linarith only [hc]
  rwa [show F = s.image (· + N) from rfl,Finset.sum_image (by
    intro i _ j _ he; exact Nat.add_right_cancel he)] at h

theorem divergent (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/8)) (hn : ¬Summable r) :
    ∀ᵐ p ∂area, ∃ᶠ i in atTop, moves i i p ∈ zone (r i) := by
  have he := (gauss_tail_pair (again_meas r) (again_step r) 0).resolve_left fun h =>
    hn (finite_sum hr h)
  have hh : ∀ᵐ p ∂invariant, p ∈ again r 0 := ae_iff.mpr he
  apply area_ac.ae_le
  exact hh

theorem convergent (hr : 0 ≤ r) (hs : Summable r) :
    ∀ᵐ p ∂area, ∀ᶠ i in atTop, r i < |(moves i i p).1-(moves i i p).2| := by
  apply area_ac.ae_le
  let E (i : ℕ) := moves i i ⁻¹' band (r i)
  have he : ∑' i, invariant (E i) ≠ ∞ := by
    have h (i : ℕ) : invariant (E i) ≤ ENNReal.ofReal (8*r i) := by
      unfold E
      rw [(preserve _).measure_preimage (measured _).nullMeasurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      change invariant.real (band (r i)) ≤ _
      linarith only [(compare_area (band (r i))).2,width (hr i)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (by norm_num) (hr i))
      (hs.mul_left 8)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem he] with p hp
  exact hp.mono fun i hi => lt_of_not_ge hi

/-- A sharp test, including all sufficiently small summable radii. -/
theorem criterion (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/8)) :
    ∀ᵐ p ∂area, (∃ᶠ i in atTop, moves i i p ∈ zone (r i)) ↔ ¬Summable r := by
  by_cases hs : Summable r
  · filter_upwards [convergent (fun i => (hr i).1) hs] with p hp
    exact ⟨fun h => (h.and_eventually hp).exists.elim fun _ he =>
      (not_lt.mpr he.1.2 he.2).elim,fun h => (h hs).elim⟩
  filter_upwards [divergent hr hs] with p hp
  exact iff_of_true hp hs

end
end Tidal.Recurrence
