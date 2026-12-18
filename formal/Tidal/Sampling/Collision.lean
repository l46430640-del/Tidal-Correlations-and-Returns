import Tidal.Sampling.Windows

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

/-! Compare a repetition at disjoint starts with a fresh draw from the
Gauss law. No restriction on the size of the alphabet is needed. -/

variable {k l m i j N : ℕ}

def mass (w : Window k l) := gaussMass k w.1 * gaussMass l w.2

theorem positive (w : Window k l) : 0 < mass w := mul_pos (mass_pos _) (mass_pos _)

def site (i : ℕ) (w : Window k l) := {p : Pair | sample k l p i = w}

theorem site_meas (i : ℕ) (w : Window k l) : MeasurableSet (site i w) :=
  measurableSet_eq_fun (sample_meas ..) measurable_const

theorem sites (i : ℕ) (w : Window k l) : invariant.real (site i w) = mass w := by
  have he : site i w =ᵐ[invariant] moves i i ⁻¹' box w := by
    filter_upwards [valid_inv] with p hp
    change (sample k l p i = w) = (moves i i p ∈ box w)
    exact propext ⟨fun h => by rw [← h]; exact (hp.moves ..).mem ..,(hp.moves ..).word⟩
  have hm : MeasurePreserving (moves i i) invariant invariant :=
    (measurePreserving_gaussMap.iterate _).prod (measurePreserving_gaussMap.iterate _)
  rw [measureReal_def,measure_congr he,hm.measure_preimage (measurable_box w).nullMeasurableSet]
  exact measureReal_prod_prod ..

theorem site_sum (i k l : ℕ) {f : Pair → ℝ} (hf : Integrable f invariant) :
    HasSum (fun w : Window k l => ∫ p in site i w, f p ∂invariant) (∫ p, f p ∂invariant) := by
  have hu : (⋃ w : Window k l, site i w) = univ := by
    exact eq_univ_iff_forall.mpr fun p => mem_iUnion.mpr ⟨sample k l p i,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint (site (k := k) (l := l) i)) := by
    intro w v hw
    exact disjoint_left.mpr fun p hp hq => hw (Eq.trans (Eq.symm hp) hq)
  simpa only [hu,setIntegral_univ] using hasSum_integral_iUnion (site_meas i) hd
    (hf.integrableOn (s := ⋃ w : Window k l, site i w))

theorem masses (k l : ℕ) : HasSum (fun w : Window k l => mass w) 1 := by
  have h := site_sum 0 k l (integrable_const (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,sites,mul_one] at h
  simpa using h

theorem known_site (w : Window k l) (hi : i+k ≤ j) (hi' : i+l ≤ j) :
    Known j j (site i w) := by
  refine ⟨site_meas ..,fun p hp _ q _ hs => ?_⟩
  exact Eq.trans (b := sample k l p i) (Prod.ext (same_word.mp (hs.1.symm.shift hi))
    (same_word.mp (hs.2.symm.shift hi'))) hp

theorem collision (w : Window k l) (hi : i+k ≤ j) (hi' : i+l ≤ j) :
    invariant.real (site i w ∩ site j w) ≤ 256*mass w*mass w := by
  have he : site j w = moves j j ⁻¹' site 0 w := by
    ext p
    simp [site,sample,moves]
  have hs : area.real (site i w ∩ site j w) ≤
      4 * area.real (site 0 w) * area.real (site i w) := by
    rw [he,measureReal_def,measureReal_def,measureReal_def]
    have hm := ENNReal.toReal_mono (by finiteness)
      ((known_site w hi hi').conditional (site_meas 0 w))
    simpa using hm
  have h₀ := (Recurrence.compare_area (site 0 w)).1
  have h₁ := (Recurrence.compare_area (site i w)).1
  rw [sites] at h₀ h₁
  apply (Recurrence.compare_area _).2.trans
  refine (mul_le_mul_of_nonneg_left (hs.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
      measureReal_nonneg (by have := positive w; positivity))) (by norm_num)).trans_eq ?_
  ring

def weight (N : ℕ) (w : Window k l) := min 1 (1/(N*mass w))

theorem weight_mem (N : ℕ) (w : Window k l) : weight N w ∈ Icc (0:ℝ) 1 := by
  have := positive w
  exact ⟨le_min zero_le_one (by positivity),min_le_left ..⟩

def matchWeight (N k l i j : ℕ) (p : Pair) :=
  hit (sample k l p j) (sample k l p i) * weight N (sample k l p i)

theorem match_mem (N k l i j : ℕ) (p : Pair) : matchWeight N k l i j p ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (hit_mem ..).1 (weight_mem ..).1,
    mul_le_one₀ (hit_mem ..).2 (weight_mem ..).1 (weight_mem ..).2⟩

theorem match_int (N k l i j : ℕ) : Integrable (matchWeight N k l i j) invariant :=
  Fluctuation.bounded ((hit_meas ..).mul
    ((measurable_of_countable (weight N)).comp (sample_meas ..))) (match_mem N k l i j)

theorem match_far (hn : 0 < N) (h : (i+k ≤ j ∧ i+l ≤ j) ∨ (j+k ≤ i ∧ j+l ≤ i)) :
    (∫ p, matchWeight N k l i j p ∂invariant) ≤ 256/N := by
  have h₁ := site_sum i k l (match_int N k l i j)
  have h₂ := (masses k l).mul_right ((256:ℝ)/N)
  rw [one_mul] at h₂
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  apply Summable.tsum_le_tsum _ h₁.summable h₂.summable
  intro w
  have he : (∫ p in site i w, matchWeight N k l i j p ∂invariant) =
      invariant.real (site i w ∩ site j w)*weight N w := by
    refine Eq.trans (setIntegral_congr_fun (site_meas ..)
      (g := (site j w).indicator (fun _ => weight N w)) ?_) ?_
    · intro p hp
      rw [matchWeight,show sample k l p i = w from hp,hit]
      by_cases h' : sample k l p j = w <;> simp [indicator,site,h']
    rw [setIntegral_indicator (site_meas ..),setIntegral_const,smul_eq_mul]
  rw [he]
  have hb : invariant.real (site i w ∩ site j w) ≤ 256*mass w*mass w := by
    rcases h with h|h
    · exact collision w h.1 h.2
    rw [inter_comm]
    exact collision w h.1 h.2
  have hp := positive w
  refine (mul_le_mul hb (min_le_right ..) (weight_mem ..).1
    (by positivity)).trans_eq ?_
  field_simp

def ratio (N k l i : ℕ) (p : Pair) :=
  visits N (sample k l p) (sample k l p i) * weight N (sample k l p i)

theorem ratio_eq (N k l i : ℕ) :
    ratio N k l i = fun p => ∑ j ∈ Finset.range N, matchWeight N k l i j p := by
  ext p
  rw [ratio,visits,Finset.sum_mul]
  rfl

theorem ratio_int (N k l i : ℕ) : Integrable (ratio N k l i) invariant := by
  rw [ratio_eq]
  exact integrable_finsetSum _ fun _ _ => match_int ..

theorem match_bound (hk : k ≤ m) (hl : l ≤ m) (hn : 0 < N) (i : ℕ) :
    (∫ p, ratio N k l i p ∂invariant) ≤ 256+2*m := by
  let s := Finset.Ico (i-m) (i+m)
  have h (j : ℕ) (_hj : j ∈ Finset.range N) :
      (∫ p, matchWeight N k l i j p ∂invariant) ≤ 256/N + if j ∈ s then 1 else 0 := by
    by_cases hc : j ∈ s
    · rw [if_pos hc]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      have ht := integral_mono (match_int N k l i j) (integrable_const (1:ℝ))
        (fun p => (match_mem N k l i j p).2)
      simpa using ht
    rw [if_neg hc,add_zero]
    rw [Finset.mem_Ico] at hc
    exact match_far hn (by omega)
  rw [ratio_eq,integral_finsetSum _ (fun _ _ => match_int ..)]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity),Finset.sum_boole]
  apply add_le_add le_rfl
  have hc : ((Finset.range N).filter fun j => j ∈ s) ⊆ s := fun _ ha =>
    (Finset.mem_filter.mp ha).2
  have hb : s.card ≤ 2*m := by rw [Nat.card_Ico]; omega
  exact_mod_cast (Finset.card_le_card hc).trans hb

end
end Tidal.Sampling
