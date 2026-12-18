import Tidal.Deviation.Blocks

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! A bounded centered observation which is locally constant on
sufficiently deep cylinders almost everywhere admits a uniform
good-block test. This includes discontinuous rank thresholds. -/

def diagSum (F : Pair → ℝ) (p : Pair) (n : ℕ) :=
  ∑ i ∈ Finset.range n, F (moves i i p)

def stable (F : Pair → ℝ) (p : Pair) :=
  ∀ᶠ k in atTop, ∀ q : Pair, Valid q → Same k k p q → F p = F q

structure Test (F : Pair → ℝ) : Prop where
  meas : Measurable F
  bound : ∀ p, |F p| ≤ 1
  centered : (∫ p, F p ∂invariant) = 0
  local_const : ∀ᵐ p ∂invariant, stable F p

variable {F : Pair → ℝ} {p q : Pair} {n k : ℕ} {δ : ℝ}

theorem Test.int (h : Test F) : Integrable F invariant :=
  (integrable_const (1:ℝ)).mono' h.meas.aestronglyMeasurable
    (Eventually.of_forall fun p => h.bound p)

theorem valid_inv : ∀ᵐ p ∂invariant, Valid p :=
  (gaussMeasure_absolutelyContinuous.prod gaussMeasure_absolutelyContinuous).ae_le valid_ae

theorem empirical (hi : Integrable F invariant) :
    ∀ᵐ p ∂invariant, Tendsto (fun n : ℕ => diagSum F p n/n) atTop (𝓝 (∫ v, F v ∂invariant)) := by
  filter_upwards [pointwise _ _ inferInstance _ ergodic_pair F hi] with p hp
  exact hp.congr fun n => by
    simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div,
      Prod.map_iterate,diagSum,moves]

theorem vanish (μ : Measure Pair) [IsFiniteMeasure μ] (E : ℕ → Set Pair)
    (he : ∀ i, MeasurableSet (E i)) (h : ∀ᵐ p ∂μ, ∀ᶠ i in atTop, p ∉ E i) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
  let G (i : ℕ) : Pair → ℝ := (E i).indicator 1
  have hi (i : ℕ) : Integrable (G i) μ := (integrable_const _).indicator (he i)
  have hv : ∀ᵐ p ∂μ, Tendsto (fun i => G i p) atTop (𝓝 ((fun _ => (0:ℝ)) p)) := by
    filter_upwards [h] with p hp
    exact tendsto_const_nhds.congr' (hp.mono fun i hi => (indicator_of_notMem hi _).symm)
  have hu := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun i => (hi i).aestronglyMeasurable) (integrable_const _)
    (fun i => Eventually.of_forall fun p => by
      by_cases h : p ∈ E i <;> simp [G,h]) hv
  simpa only [G,integral_indicator_one (he _),integral_zero] using hu

def marked (P : Pair → Prop) (k : ℕ) :=
  ⋃ w : GaussWords k × GaussWords k, ⋃ (_ : ∃ p ∈ box w, Valid p ∧ P p), box w

theorem mem_marked {P : Pair → Prop} (hp : Valid p) :
    p ∈ marked P k ↔ ∃ q, Valid q ∧ Same k k p q ∧ P q := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨⟨q,hq,hv,h'⟩,h''⟩ := mem_iUnion.mp hw
    exact ⟨q,hv,hp.agree hv h'' hq,h'⟩
  rintro ⟨q,hq,hh,h⟩
  have he : words k k q = words k k p :=
    Prod.ext (same_word.mp hh.1).symm (same_word.mp hh.2).symm
  have hm : q ∈ box (words k k p) := by rw [← he]; exact hq.mem ..
  exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨q,hm,hq,h⟩,hp.mem ..⟩⟩

theorem known_marked (P : Pair → Prop) (k : ℕ) : Known k k (marked P k) := by
  constructor
  · exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => measurable_box w
  intro p h hp q hq hh
  obtain ⟨r,hr,he,h'⟩ := (mem_marked hp).mp h
  exact (mem_marked hq).mpr ⟨r,hr,⟨fun i hi => (hh.1 i hi).symm.trans (he.1 i hi),
    fun i hi => (hh.2 i hi).symm.trans (he.2 i hi)⟩,h'⟩

def uncertain (F : Pair → ℝ) (k : ℕ) :=
  marked (fun p => ∃ q, Valid q ∧ Same k k p q ∧ F p ≠ F q) k

theorem Test.rare (h : Test F) :
    Tendsto (fun k => invariant.real (uncertain F k)) atTop (𝓝 0) := by
  apply vanish invariant (uncertain F) fun _ => (known_marked ..).meas
  filter_upwards [valid_inv,h.local_const] with p hp hst
  filter_upwards [hst] with k hk he
  obtain ⟨q,hq,hs,r,hr,ht,hne⟩ := (mem_marked hp).mp he
  exact hne ((hk q hq hs).symm.trans (hk r hr ⟨fun i hi => (hs.1 i hi).trans (ht.1 i hi),
    fun i hi => (hs.2 i hi).trans (ht.2 i hi)⟩))

def ambiguous (F : Pair → ℝ) (k : ℕ) : Pair → ℝ := (uncertain F k).indicator 1
def bad (F : Pair → ℝ) (δ : ℝ) (n : ℕ) := marked (fun p => δ*n < |diagSum F p n|) n

theorem Test.variation (h : Test F) (hp : Valid p) (hq : Valid q) (he : Same k k p q) :
    |F q-F p| ≤ 2*ambiguous F k p := by
  by_cases hb : p ∈ uncertain F k
  · rw [ambiguous,indicator_of_mem hb,Pi.one_apply]
    exact (abs_sub ..).trans (by linarith [h.bound p,h.bound q])
  have ht : F p = F q := by
    by_contra hn
    have hi : Same k k p p := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact hb ((mem_marked hp).mpr ⟨p,hp,hi,q,hq,he,hn⟩)
  rw [ambiguous,indicator_of_notMem hb,ht]
  simp

theorem Test.run (h : Test F) (hp : Valid p) (hq : Valid q) (he : Same (n+k) (n+k) p q) :
    |diagSum F q (n+k)| ≤ |diagSum F p n|+2*diagSum (ambiguous F k) p n+k := by
  have hd : |diagSum F q n - diagSum F p n| ≤ 2*diagSum (ambiguous F k) p n := by
    rw [diagSum,diagSum,diagSum,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    have hl := Nat.add_le_add_right (Finset.mem_range.mp hi).le k
    exact h.variation (hp.moves ..) (hq.moves ..) (he.shift hl hl)
  have hv : |diagSum F q n| ≤ |diagSum F p n|+2*diagSum (ambiguous F k) p n := by
    linarith [(abs_sub_abs_le_abs_sub (diagSum F q n) (diagSum F p n))]
  rw [diagSum,Finset.sum_range_add]
  refine (abs_add_le ..).trans (add_le_add hv ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range k) (fun i _ => h.bound (moves (n+i) (n+i) q))

theorem Test.blocks (h : Test F) (hd : 0 < δ) (c : ℝ) :
    ∃ L : ℕ, 0 < L ∧ 4*area (bad F δ L) ≤ ENNReal.ofReal (exp (-c)) := by
  have h0 := h.rare
  obtain ⟨k,hk⟩ := (h0.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/8))).exists
  have hA : MeasurableSet (uncertain F k) := (known_marked ..).meas
  have hu : Integrable (ambiguous F k) invariant := (integrable_const _).indicator hA
  have he : (∫ p, ambiguous F k p ∂invariant) = invariant.real (uncertain F k) :=
    integral_indicator_one hA
  have hm := empirical h.int
  rw [h.centered] at hm
  have hf := empirical hu
  rw [he] at hf
  have hv : ∀ᵐ p ∂area, ∀ᶠ n : ℕ in atTop, p ∉ bad F δ (n+k) := by
    filter_upwards [valid_ae,area_ac.ae_le hm,area_ac.ae_le hf] with p hp h1 h2
    have hl : invariant.real (uncertain F k) < δ/4 := lt_trans hk (by linarith)
    have ha := h1.abs
    rw [abs_zero] at ha
    filter_upwards [ha.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/4)),
      h2.eventually (gt_mem_nhds hl),eventually_gt_atTop (0:ℕ),
      (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)).eventually
        (gt_mem_nhds (by positivity : (0:ℝ) < δ/4))] with n hn hn' hn0 hr hh
    have hn1 : 0 < (n:ℝ) := by positivity
    rw [abs_div,abs_of_pos hn1,div_lt_iff₀ hn1] at hn
    rw [div_lt_iff₀ hn1] at hn' hr
    obtain ⟨q,hq,hs,hh'⟩ := (mem_marked hp).mp hh
    push_cast at hh'
    linarith only [hh',h.run hp hq hs,hn,hn',hr,mul_nonneg hd.le (Nat.cast_nonneg k)]
  have ht := vanish area (fun n => bad F δ (n+k)) (fun n => (known_marked ..).meas) hv
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < exp (-c)/4)))).exists
  refine ⟨n+k,by omega,?_⟩
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_toReal (measure_ne_top area _),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by rw [measureReal_def] at hn'; linarith)

end
end Tidal.Deviation
