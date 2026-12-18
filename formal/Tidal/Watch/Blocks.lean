import Tidal.Watch.Moving

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-- Uniform control of *moving* blocks, including those starting
exponentially far into the record. -/
structure Regular (S : Set ℝ) : Prop where
  point : ∀ x ∈ S, Point x
  blocks : ∀ δ > 0, ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ∀ a : ℕ,
    B*log (size a) ≤ n → |sum (gaussMap^[a] x) n-h*n| ≤ δ*n

/-- At tolerance j discard a summable exceptional set. Almost every
phase then belongs to one piece with simultaneous bounds at every
sufficiently small tolerance. -/
theorem cover :
    ∃ S : ℕ → Set ℝ, (∀ i, MeasurableSet (S i)) ∧ (∀ i, Regular (S i)) ∧
      ∀ᵐ x ∂phase, ∃ i, x ∈ S i := by
  choose B hB hb using fun j => moving_at (tol_pos j)
  let E := fun j N : ℕ => {x | ∀ n : ℕ, N ≤ n → ∀ a : ℕ,
    B j*log (size a) ≤ n → |sum (gaussMap^[a] x) n-h*n| ≤ tol j*n}
  have hm (j N) : MeasurableSet (E j N) := by
    simp only [E,ofPred_forall]
    repeat' refine MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (((measurable_run cost_meas _).comp
      (measurable_gaussMap.iterate _)).sub measurable_const).norm measurable_const
  have ht (j : ℕ) : ∃ N, phase (E j N)ᶜ ≤ ENNReal.ofReal (exp (-1*j)) := by
    have he : phase (⋂ N, (E j N)ᶜ) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hb j))
      intro x h hx
      obtain ⟨N,hN⟩ := eventually_atTop.mp hx
      exact mem_iInter.mp h N hN
    have ha : Antitone (fun N => (E j N)ᶜ) := fun a b hab => compl_subset_compl.mpr
      (fun _ hx n hn => hx n (hab.trans hn))
    have h := tendsto_measure_iInter_atTop (μ := phase)
      (fun N => (hm j N).compl.nullMeasurableSet) ha ⟨0,measure_ne_top phase _⟩
    rw [he] at h
    exact (h.eventually_le_const (ENNReal.ofReal_pos.mpr (exp_pos (-1*j)))).exists
  choose N hN using ht
  let S := fun i => {x | Point x} ∩ ⋂ j ≥ i, E j (N j)
  have hp : MeasurableSet {x | Point x} :=
    measurableSet_Ioo.inter (countable_range (fun q : ℚ => (q:ℝ))).measurableSet.compl
  refine ⟨S,fun i => hp.inter (MeasurableSet.biInter (to_countable _)
    fun j _ => hm _ _),fun i => ⟨fun _ hx => hx.1,?_⟩,?_⟩
  · intro δ hd
    obtain ⟨j,hj,he⟩ := ((eventually_ge_atTop i).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hd)).exists
    refine ⟨B j,hB j,?_⟩
    filter_upwards [eventually_ge_atTop (N j)] with n hn x hx a ha
    exact (mem_iInter₂.mp hx.2 j hj n hn a ha).trans
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n))
  filter_upwards [point_ae,bc (exp_summable one_pos)
    (Eventually.of_forall hN)] with x hx he
  obtain ⟨i,hi⟩ := eventually_atTop.mp he
  exact ⟨i,hx,mem_iInter₂.mpr fun j hj => not_not.mp (hi j hj)⟩

theorem moving_ae : ∀ᵐ x ∂phase, Regular {x} := by
  obtain ⟨S,_,hr,ha⟩ := cover
  filter_upwards [ha] with x hx
  obtain ⟨i,hi⟩ := hx
  have hs : {x} ⊆ S i := singleton_subset_iff.mpr hi
  refine ⟨fun _ h => (hr i).point _ (hs h),fun δ hd => ?_⟩
  obtain ⟨B,hB,hb⟩ := (hr i).blocks δ hd
  exact ⟨B,hB,hb.mono fun _ h _ hx => h _ (hs hx)⟩

def time (x : ℝ) (k : ℕ) := 2*log (Q x k)

variable {S : Set ℝ}

theorem Regular.asymptotic (hr : Regular S) {ι : Type*} {l : Filter ι} {a j : ι → ℕ}
    {Z : ι → ℝ} (hz : ∀ᶠ i in l, Z i ∈ S) (hj : Tendsto j l atTop)
    (ha : Tendsto (fun i => log (size (a i))/j i) l (𝓝 0)) :
    Tendsto (fun i => sum (gaussMap^[a i] (Z i)) (j i)/j i) l (𝓝 h) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨B,hB,hb⟩ := hr.blocks (δ/2) (by positivity)
  filter_upwards [hz,hj.eventually hb,hj.eventually (eventually_gt_atTop 0),
    ha.eventually_le_const (by positivity : 0 < 1/B)] with i hx hi hp hq
  have ht : 0 < (j i:ℝ) := by positivity
  rw [div_le_div_iff₀ ht hB,one_mul,mul_comm] at hq
  rw [Real.dist_eq,div_sub' ht.ne',mul_comm _ h,abs_div,abs_of_pos ht,div_lt_iff₀ ht]
  linarith [hi _ hx (a i) hq,mul_pos hd ht]

theorem Regular.limit (hr : Regular S) {ι : Type*} {l : Filter ι} {Z : ι → ℝ} {n : ι → ℕ}
    (hz : ∀ᶠ i in l, Z i ∈ S) (hn : Tendsto n l atTop) :
    Tendsto (fun i => Watch.time (Z i) (n i)/n i) l (𝓝 h) := by
  have ht : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_iff.mpr hn
  have he := hr.asymptotic (a := fun _ => 0) hz hn (ht.const_div_atTop _)
  simp only [Function.iterate_zero,id_eq] at he
  have hl := he.sub (ht.const_div_atTop (2*log 2))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl he ?_ ?_ <;>
    filter_upwards [hz] with i hi
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      ((hr.point _ hi).logQ _).2) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right ((hr.point _ hi).logQ _).1 (Nat.cast_nonneg _)

theorem Regular.increment (hr : Regular S) : ∃ C ≥ 0, ∀ x ∈ S, Calm C x := by
  obtain ⟨B,hB,he⟩ := hr.blocks 1 one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let K := ((N:ℝ)+1)/log 2 + B + 1
  have h0 := hpos
  have hp := log_two_pos
  have hk : 1 ≤ K := by unfold K; exact le_add_of_nonneg_left (by positivity)
  let C := (h+1)*K+2
  have hC : 0 < C := by unfold C K; positivity
  refine ⟨C,hC.le,fun x h' a n => ?_⟩
  have hx := hr.point _ h'
  let j := N+n+span B a
  have ht : B*log (size a) ≤ j := (span_bounds hB.le a).1.trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hl := hN j (by unfold j; omega) x h' a ht
  have hu : log 2 ≤ log (size a) := log_le_log (by norm_num) (size_le _)
  have hg : (j:ℝ) ≤ K*(n+log (size a)) := by
    have hv : (N:ℝ)+1 ≤ ((N:ℝ)+1)/log 2*log (size a) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      gcongr
    unfold j
    push_cast
    rw [mul_add]
    have hr := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) hk
    have hs := (span_bounds hB.le a).2
    unfold K at *
    linarith
  have hd : sum x (a+n) = sum x a + sum (gaussMap^[a] x) n := birkhoffSum_add ..
  have hf := sum_mono (hx.iter a) (show n ≤ j by unfold j; omega)
  have hb := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ h+1)
  unfold C
  linarith only [(hx.logQ (a+n)).1,(hx.logQ a).2,hd,hf,(abs_le.mp hl).2,hb,hu,
    Nat.cast_nonneg (α := ℝ) n]

end
end Tidal.Watch
