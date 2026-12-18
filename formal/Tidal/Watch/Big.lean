import Tidal.Watch.Past

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The contribution of extremely large digits has arbitrarily
small exponential moment above one. -/

def d (x : ℝ) := (digit x 0:ℝ)+1
def high (N : ℕ) (x : ℝ) := if (N:ℝ) ≤ 2*log (d x) then log (d x)/2 else 0
def envelope (x : ℝ) := √2 * x^(-(1/2:ℝ))

variable {x : ℝ} {N : ℕ}

theorem d_pos (x : ℝ) : 1 ≤ d x := by simp [d]

theorem cost_nonneg (hx : Point x) : 0 ≤ cost x := by
  unfold cost
  linarith [log_nonpos hx.1.1.le hx.1.2.le]

theorem cost_d (hx : Point x) : cost x ≤ 2*log (d x) := by
  have hl := log_le_log (one_div_pos.mpr hx.1.1) (show 1/x ≤ d x from (Nat.lt_floor_add_one _).le)
  rw [one_div,log_inv] at hl
  unfold cost
  linarith

theorem md : Measurable d := ((measurable_of_countable (Nat.cast (R := ℝ))).comp (mdigit 0)).add measurable_const
theorem mhigh (N : ℕ) : Measurable (high N) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.mul md.log))
    (md.log.div_const 2) measurable_const

theorem past_high (N : ℕ) : Past 1 (high N) := by
  intro x y hx hy he
  have hd : d x = d y := by rw [d,d,← hx.nat_digit,← hy.nat_digit,he 0 (by decide)]
  rw [high,high,hd]

theorem high_nonneg (N : ℕ) (x : ℝ) : 0 ≤ high N x := by
  unfold high
  split
  · exact div_nonneg (log_nonneg (d_pos _)) (by norm_num)
  exact le_rfl

theorem excess_nonneg (N : ℕ) (x : ℝ) : 0 ≤ excess (high N) x :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (high_nonneg _ _))

theorem envelope_int : Integrable envelope phase :=
  Integrable.const_mul ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
    (by norm_num : (-1:ℝ)< -(1/2))) _

theorem majorant (N : ℕ) (hx : Point x) : ‖excess (high N) x‖ ≤ envelope x := by
  have hp := hx.1.1
  have hd : d x ≤ 2/x := by
    have hl : (digit x 0:ℝ) ≤ 1/x := Nat.floor_le (by change 0 ≤ 1/x; positivity)
    unfold d
    rw [le_div_iff₀ hp]
    nlinarith [hx.1.2,(le_div_iff₀ hp).mp hl]
  have hd0 := one_pos.trans_le (d_pos x)
  rw [Real.norm_of_nonneg (excess_nonneg _ _),excess,envelope,rpow_neg hp.le,
    ← sqrt_eq_rpow,← div_eq_mul_inv,← sqrt_div (by norm_num : (0:ℝ)≤2)]
  refine le_trans ?_ (sqrt_le_sqrt hd)
  unfold high
  split
  · rw [exp_half,exp_log hd0]; linarith
  simp

theorem small_excess {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (∫⁻ x, ENNReal.ofReal (excess (high N) x) ∂phase) ≤ ENNReal.ofReal c := by
  have hm (N : ℕ) : Measurable (excess (high N)) := (mhigh N).exp.sub measurable_const
  have he (N : ℕ) : ∀ᵐ x ∂phase, ‖excess (high N) x‖ ≤ envelope x :=
    point_ae.mono fun _ hx => majorant _ hx
  have ht : ∀ᵐ x ∂phase, Tendsto (fun N => excess (high N) x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*log (d x)))]
      with N hN
    simp only [excess,high,if_neg hN.not_ge,exp_zero,sub_self]
  have hv := tendsto_integral_of_dominated_convergence (F := fun N => excess (high N))
    (f := fun _ => 0) envelope (fun N => (hm N).aestronglyMeasurable) envelope_int he ht
  rw [integral_zero] at hv
  filter_upwards [hv.eventually_le_const hc] with N hN
  rw [← ofReal_integral_eq_lintegral_ofReal (envelope_int.mono' (hm N).aestronglyMeasurable
    (he N)) (Eventually.of_forall (excess_nonneg N))]
  exact ENNReal.ofReal_le_ofReal hN

def grid (N : ℕ) (x : ℝ) := min (N:ℝ) (⌈(N:ℝ)*cost x⌉₊/(N:ℝ))
def avg (N : ℕ) := ∫ x, grid N x ∂gaussMeasure

theorem measurable_grid (N : ℕ) : Measurable (grid N) := by
  have hc : Measurable cost := measurable_const.mul measurable_id.log
  exact measurable_const.min (((measurable_of_countable (Nat.cast (R := ℝ))).comp
    (measurable_const.mul hc).nat_ceil).div_const _)

theorem grid_range (N : ℕ) (x : ℝ) : 0 ≤ grid N x ∧ grid N x ≤ N :=
  ⟨by unfold grid; positivity,min_le_left ..⟩

theorem grid_upper (hx : Point x) (hN : 0 < N) : grid N x ≤ cost x+1/N := by
  apply (min_le_right ..).trans
  have hp : 0 < (N:ℝ) := by positivity
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith [Nat.ceil_lt_add_one (mul_nonneg hp.le (cost_nonneg hx))]

theorem grid_lower (x : ℝ) (hN : 0 < N) :
    min (N:ℝ) (cost x) ≤ grid N x := by
  refine min_le_min_left _ ?_
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm]
  exact Nat.le_ceil _

theorem grid_error (hx : Point x) (hN : 0 < N) :
    cost x ≤ grid N x + 4*high N x := by
  unfold high
  split
  · linarith [cost_d hx,(grid_range N x).1]
  next hn =>
    have he := (cost_d hx).trans (lt_of_not_ge hn).le
    simpa only [min_eq_right he,mul_zero,add_zero] using grid_lower x hN

theorem grid_limit : Tendsto avg atTop (𝓝 h) := by
  have hg : ∀ᵐ x ∂gaussMeasure, Point x :=
    ae_gaussMeasure_mem_unit.and ae_gaussMeasure_irrational
  have he : ∀ᵐ x ∂gaussMeasure, Tendsto (fun N => grid N x) atTop (𝓝 (cost x)) := by
    filter_upwards [hg] with x hx
    have ht := (tendsto_const_div_atTop_nhds_zero_nat 1).const_add (cost x)
    rw [add_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [eventually_gt_atTop 0,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (cost x))] with n hn h
      simpa only [min_eq_right h] using grid_lower x hn
    exact (eventually_gt_atTop 0).mono fun _ => grid_upper hx
  rw [← mean]
  apply tendsto_integral_of_dominated_convergence (F := grid) (fun x => cost x+1)
    (fun n => (measurable_grid n).aestronglyMeasurable) (integrable_cost.add (integrable_const 1)) _ he
  intro n
  filter_upwards [hg] with x hx
  rw [Real.norm_of_nonneg (grid_range _ _).1]
  rcases n.eq_zero_or_pos with h|h
  · simp only [h,grid,Nat.cast_zero,div_zero,min_self]; linarith [cost_nonneg hx]
  exact (grid_upper hx h).trans (add_le_add le_rfl
    (div_le_self zero_le_one (by exact_mod_cast h)))

theorem grid_fixed (hN : 0 < N) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ n in atTop, ∀ y, Point y → Agree n x y → grid N x = grid N y := by
  let t := fun j : ℕ => exp (-(j:ℝ)/(2*N))
  have ht (j : ℕ) (x : ℝ) (h : Point x) : j < ⌈(N:ℝ)*cost x⌉₊ ↔ x < t j := by
    rw [Nat.lt_ceil,← log_lt_log_iff h.1.1 (show 0 < t j from exp_pos _)]
    unfold t cost
    rw [log_exp,lt_div_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  filter_upwards [ae_all_iff.mpr fun i => stable_lt (a := t i),
    ae_gaussMeasure_mem_unit,ae_gaussMeasure_irrational] with x hx h0 hi
  let j := ⌈(N:ℝ)*cost x⌉₊
  have hp : Point x := ⟨h0,hi⟩
  filter_upwards [hx j,hx (j-1)] with n hn hm y hy hs
  have he : j = ⌈(N:ℝ)*cost y⌉₊ := by
    have h1 := (ht j x hp).trans ((hn _ hy hs).trans (ht j y hy).symm)
    have h2 := (ht (j-1) x hp).trans ((hm _ hy hs).trans (ht (j-1) y hy).symm)
    unfold j at *
    omega
  unfold j at he
  rw [grid,grid,he]

def normalized (N : ℕ) (p : Pair) := (grid N p.1-avg N)/N
def extreme (f : ℝ → ℝ) (u c : ℝ) (n : ℕ) := {x | c*n < |run f n x-u*n|}

theorem extreme_meas {f : ℝ → ℝ} (hf : Measurable f) (u c : ℝ) (n : ℕ) :
    MeasurableSet (extreme f u c n) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_run hf n).sub measurable_const))

theorem normal_test (hN : 0 < N) : Test (normalized N) := by
  have hp : 0 < (N:ℝ) := by positivity
  have hi : Integrable (grid N) gaussMeasure := (integrable_const (N:ℝ)).mono'
    (measurable_grid N).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (grid_range _ _).1]; exact (grid_range _ _).2)
  have hl : 0 ≤ avg N := integral_nonneg fun x => (grid_range _ _).1
  have hu : avg N ≤ N := by
    have ht := integral_mono hi (integrable_const (N:ℝ)) fun x => (grid_range _ _).2
    simpa only [integral_const,probReal_univ,one_smul,avg] using ht
  constructor
  · exact (((measurable_grid N).comp measurable_fst).sub measurable_const).div_const _
  · intro p
    rw [normalized,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith [(grid_range N p.1).1,(grid_range N p.1).2]
  · have hm : invariant.map Prod.fst = gaussMeasure := by simp [Measure.map_fst_prod]
    have hn : Integrable (fun p : Pair => grid N p.1) invariant :=
      (integrable_map_measure (measurable_grid N).aestronglyMeasurable
        measurable_fst.aemeasurable).mp (by rw [hm]; exact hi)
    have he : (∫ p, grid N p.1 ∂invariant) = avg N := by
      rw [← integral_map_of_stronglyMeasurable measurable_fst
        (measurable_grid N).stronglyMeasurable,hm]
      rfl
    unfold normalized
    rw [integral_div,integral_sub hn (integrable_const _),he,integral_const,probReal_univ,one_smul,
      sub_self,zero_div]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (grid_fixed hN)] with p hp
  filter_upwards [hp] with n hn q hq hs
  rw [normalized,normalized,hn _ hq.1 hs.1]

theorem grid_exponential (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ n in atTop,
      phase (extreme (grid N) (avg N) δ n) ≤ ENNReal.ofReal (exp (-c*n)) := by
  have hp : 0 < (N:ℝ) := by positivity
  obtain ⟨c,hc,he⟩ := (normal_test hN).exponential (div_pos hδ hp)
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  have hs : (extreme (grid N) (avg N) δ n ×ˢ (univ : Set ℝ)) ⊆
      dev (normalized N) (δ/N) n := by
    intro p h
    have hh := h.1
    simp only [dev,extreme,mem_ofPred_eq,diagSum,normalized,moves,Prod.map,← Finset.sum_div,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,run,birkhoffSum,
      abs_div,abs_of_pos hp] at hh ⊢
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hp,mul_comm (n:ℝ)]
    exact hh
  simpa only [Measure.prod_prod,measure_univ,mul_one] using (measure_mono hs).trans hn

end
end Tidal.Watch
