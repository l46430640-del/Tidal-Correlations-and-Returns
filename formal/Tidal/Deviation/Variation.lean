import Tidal.Deviation.Survivors

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! Total variation for the joint word law. Even the bounded statistic
can be chosen after seeing both records and the proposed matching. -/

open Trial
variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {W : (ℕ → Pair) → ι} {k : ℕ}

def labels (u : Trial) (W : (ℕ → Pair) → ι) :=
  listed W u.p (indices u.N u.s) (indices u.N u.t)

def observed (k : ℕ) (W : (ℕ → Pair) → ι) (u : Trial) :=
  empiricalMass (labels u W) (u.starts k-1)

theorem Label.coordinate (h : Label W k) (v : ι) :
    Tendsto (fun u => observed k W u v) reliable (𝓝 (mass W v)) := by
  have ht := (average (h.local_atom v) (h.test v)).add_const (mass W v)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [full k] with u hu
  rw [observed,empiricalMass,Nat.sub_add_cancel hu]
  have he : u.total k (atom W v) =
      (∑ i ∈ Finset.range (u.starts k), if v = labels u W i then (1:ℝ) else 0) -
        (u.starts k)*mass W v := by
    simp only [Trial.total,listSum,onList,atom,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,labels,listed]
    rfl
  rw [he,inv_mul_eq_div]
  field_simp
  ring

def variation (k : ℕ) (W : (ℕ → Pair) → ι) (u : Trial) :=
  ∑' v, |observed k W u v-mass W v|

theorem Label.variation_of (h : Label W k) (hv : ∀ v,
    Tendsto (fun u => observed k W u v) reliable (𝓝 (mass W v))) :
    Tendsto (variation k W) reliable (𝓝 0) := by
  have hq (v) : 0 ≤ mass W v := measureReal_nonneg
  have hp (u v) : 0 ≤ observed k W u v := empiricalMass_nonneg ..
  have hm : Tendsto (fun u => ∑' v, min (observed k W u v) (mass W v)) reliable
      (𝓝 (∑' v, mass W v)) := by
    apply tendsto_tsum_of_dominated_convergence h.prob.summable
    · intro v
      simpa using (hv v).min
        (tendsto_const_nhds : Tendsto (fun _ : Trial => mass W v) reliable (𝓝 (mass W v)))
    · exact .of_forall fun u v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp u v) (hq v))]
        exact min_le_right ..
  rw [h.prob.tsum_eq] at hm
  have he (u : Trial) := probability_mass_l1_identity (hp u) hq (empiricalMass_hasSum ..) h.prob
  have ht := (hm.const_mul 2).const_sub 2
  rw [mul_one,sub_self] at ht
  refine ht.congr' ?_
  exact .of_forall fun u => (he u).symm

theorem Label.variation_limit (h : Label W k) :
    Tendsto (variation k W) reliable (𝓝 0) :=
  h.variation_of h.coordinate

def meanOn (k : ℕ) (W : (ℕ → Pair) → ι) (u : Trial) (F : ι → ℝ) :=
  (∑ i ∈ Finset.range (u.starts k), F (labels u W i))/u.starts k

theorem Label.uniform_bound (h : Label W k) {u : Trial} (hu : 0 < u.starts k)
    {F : ι → ℝ} (hf : ∀ v, |F v| ≤ 1) :
    |meanOn k W u F - ∫ p, F (readout W p) ∂invariant| ≤ variation k W u := by
  have hp (v) : 0 ≤ observed k W u v := empiricalMass_nonneg ..
  have hq (v) : 0 ≤ mass W v := measureReal_nonneg
  have ht := probability_weighted_difference_le hp hq (empiricalMass_hasSum ..) h.prob hf
  rw [one_mul,(h.law hf).tsum_eq] at ht
  unfold observed at ht
  rw [(empiricalMass_weighted_hasSum _ _ _).tsum_eq,Nat.sub_add_cancel hu,inv_mul_eq_div] at ht
  exact ht

def Uniform (k : ℕ) (W : (ℕ → Pair) → ι) (δ : ℝ) (u : Trial) :=
  0 < u.starts k ∧ variation k W u ≤ δ ∧
    ∀ F : ι → ℝ, (∀ v, |F v| ≤ 1) →
      |meanOn k W u F - ∫ p, F (readout W p) ∂invariant| ≤ δ

theorem Label.exponential (h : Label W k) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∃ E, MeasurableSet E ∧
      area E ≤ ENNReal.ofReal (exp (-c*N)) ∧
        ∀ u : Trial, u.N = N → u.holes ≤ η*N → u.p ∉ E → Uniform k W δ u := by
  have ht : ∀ᶠ u in reliable, Uniform k W δ u := by
    filter_upwards [full k,h.variation_limit.eventually_lt_const hd] with u hu hv
    exact ⟨hu,hv.le,fun _ hf => (h.uniform_bound hu hf).trans hv.le⟩
  obtain ⟨η,hη,c,hc,hh⟩ := ht
  refine ⟨η,hη,c,hc,?_⟩
  filter_upwards [hh] with N hn
  obtain ⟨E,he,hf⟩ := hn
  exact ⟨toMeasurable area E,measurableSet_toMeasurable ..,by rwa [measure_toMeasurable],
    fun u he' hh hp => hf u he' hh (fun k => hp (subset_toMeasurable area E k))⟩

theorem exponential_records (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∃ E, MeasurableSet E ∧
      area E ≤ ENNReal.ofReal (exp (-c*N)) ∧
        ∀ u : Trial, u.N = N → u.holes ≤ η*N → u.p ∉ E → Uniform k (record k) δ u :=
  (record_label k).exponential hd

/-- A single typical pair works for every window length, every test
chosen on that window, and every admissible matching. -/
def Protected (p : Pair) :=
  ∀ k : ℕ, ∀ δ > 0, ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ u : Trial,
    u.N = N → u.p = p → u.holes ≤ η*N → Uniform k (record k) δ u

theorem protected_ae : ∀ᵐ p ∂area, Protected p := by
  let D (i : ℕ) := 1/((i:ℝ)+1)
  have aux (k i : ℕ) : ∀ᵐ p ∂area, ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ u : Trial,
      u.N = N → u.p = p → u.holes ≤ η*N → Uniform k (record k) (D i) u := by
    obtain ⟨η,hη,c,hc,hh⟩ := exponential_records k (show 0 < D i by unfold D; positivity)
    let U (N : ℕ) := {p | ∃ u : Trial, u.N = N ∧ u.p = p ∧ u.holes ≤ η*N ∧
      ¬ Uniform k (record k) (D i) u}
    have hU : ∀ᶠ N in atTop, area (U N) ≤ ENNReal.ofReal (exp (-c*N)) := by
      filter_upwards [hh] with N hn
      obtain ⟨E,_,he,hu⟩ := hn
      apply le_trans _ he
      apply measure_mono
      rintro p ⟨u,ht,rfl,hv,hf⟩
      exact by_contra fun hp => hf (hu u ht hv hp)
    filter_upwards [bc (exp_summable hc) hU] with p hp
    refine ⟨η,hη,?_⟩
    filter_upwards [hp] with N hN u he hh hl
    exact by_contra fun hv => hN ⟨u,he,hh,hl,hv⟩
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (aux k)] with p hp k δ hd
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd).exists
  obtain ⟨η,hη,hg⟩ := hp k i
  refine ⟨η,hη,?_⟩
  filter_upwards [hg] with N hn u he hu hh
  obtain ⟨h₁,h₂,h₃⟩ := hn u he hu hh
  exact ⟨h₁,h₂.trans hi.le,fun F hf => (h₃ F hf).trans hi.le⟩

end
end Tidal.Deviation
