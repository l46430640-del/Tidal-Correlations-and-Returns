import Tidal.Sampling.Collision

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

variable {k l m i j N : ℕ}

def costError (k : ℕ) (x : ℝ) := |sum x k - k*h| + 2*log 2

def meanError (k : ℕ) := ∫ x, costError k x ∂gaussMeasure

theorem costError_int (k : ℕ) : Integrable (costError k) gaussMeasure :=
  ((integrals k).1.sub (integrable_const _)).abs.add (integrable_const _)

theorem costError_pos (k : ℕ) (x : ℝ) : 0 ≤ costError k x :=
  add_nonneg (abs_nonneg _) (by have := log_two_pos; positivity)

theorem meanError_nonneg (k : ℕ) : 0 ≤ meanError k := integral_nonneg (costError_pos _)

theorem cost_nonneg {x : ℝ} (hx : Point x) (k : ℕ) : 0 ≤ sum x k := by
  unfold sum birkhoffSum
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (log_nonpos (hx.iter i).1.1.le (hx.iter i).1.2.le)

theorem truncated :
    Tendsto (fun k : ℕ => ∫ x, min (sum x k/k) h ∂gaussMeasure) atTop (𝓝 h) := by
  have hm (k : ℕ) : Integrable (fun x => min (sum x k/k) h) gaussMeasure :=
    ((integrals k).1.div_const k).inf (integrable_const _)
  have hp := gaussMeasure_absolutelyContinuous.ae_le typical_ae
  have hb (k : ℕ) : ∀ᵐ x ∂gaussMeasure, ‖min (sum x k/k) h‖ ≤ h := by
    filter_upwards [hp] with x hx
    rw [Real.norm_of_nonneg (le_min (div_nonneg (cost_nonneg hx.1 _) (Nat.cast_nonneg _))
      hpos.le)]
    exact min_le_right ..
  have ht : ∀ᵐ x ∂gaussMeasure, Tendsto (fun k : ℕ => min (sum x k/k) h) atTop (𝓝 h) := by
    filter_upwards [hp] with x hx
    simpa using hx.2.min (tendsto_const_nhds (x := h))
  simpa using tendsto_integral_of_dominated_convergence (fun _ => h)
    (fun k => (hm k).aestronglyMeasurable) (integrable_const _) hb ht

theorem meanError_small : Tendsto (fun k : ℕ => meanError k / k) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := h)).sub truncated).const_mul 2
  have hh := ht.add (tendsto_const_nhds.div_atTop
    (a := 2*log (2:ℝ)) tendsto_natCast_atTop_atTop)
  rw [sub_self,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp : (0:ℝ) < k := by positivity
  have he (x : ℝ) : costError k x/k = sum x k/k + h -
      2*min (sum x k/k) h + 2*log 2/k := by
    rw [costError,add_div,← abs_of_pos hp,← abs_div,abs_of_pos hp,
      sub_div,mul_div_cancel_left₀ _ hp.ne',abs_eq_max_neg]
    rcases le_total (sum x k/k) h with h₁|h₁
    · rw [min_eq_left h₁,max_eq_right (by linarith)]
      ring
    rw [min_eq_right h₁,max_eq_left (by linarith)]
    ring
  have hi := (integrals k).1.div_const (k:ℝ)
  have hj : Integrable (fun x => min (sum x k/k) h) gaussMeasure :=
    hi.inf (integrable_const _)
  rw [meanError,← integral_div]
  simp_rw [he]
  erw [integral_add ((hi.add (integrable_const h)).sub (hj.const_mul 2)) (integrable_const _),
    integral_sub (hi.add (integrable_const h)) (hj.const_mul 2),
    integral_add hi (integrable_const _),integral_div,(integrals k).2,integral_const_mul (2:ℝ),
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  rw [mul_div_cancel_left₀ _ hp.ne']
  ring

def penalty (k l i : ℕ) (p : Pair) :=
  costError k (gaussMap^[i] p.1) + costError l (gaussMap^[i] p.2)

theorem penalty_mean (k l i : ℕ) : Integrable (penalty k l i) invariant ∧
    (∫ p, penalty k l i p ∂invariant) = meanError k + meanError l := by
  have aux (k : ℕ) {g : Pair → ℝ} (hm : MeasurePreserving g invariant gaussMeasure) :
      Integrable (fun p => costError k (g p)) invariant ∧
      (∫ p, costError k (g p) ∂invariant) = meanError k := by
    refine ⟨hm.integrable_comp_of_integrable (costError_int k),?_⟩
    rw [← integral_map hm.measurable.aemeasurable
      (by rw [hm.map_eq]; exact (costError_int k).aestronglyMeasurable),hm.map_eq]
    rfl
  obtain ⟨ha,he⟩ := aux k ((measurePreserving_gaussMap.iterate i).comp measurePreserving_fst)
  obtain ⟨hb,hf⟩ := aux l ((measurePreserving_gaussMap.iterate i).comp measurePreserving_snd)
  exact ⟨ha.add hb,(integral_add ha hb).trans (congrArg₂ (· + ·) he hf)⟩

def target (N k l : ℕ) := min (((k:ℝ)+l)*h) (log N)

theorem typical_cost {p : Pair} (hp : Valid p) (k l i N : ℕ) :
    |min (-log (mass (sample k l p i))) (log N) - target N k l| ≤ penalty k l i p := by
  have h₁ {x : ℝ} (hx : Point x) (k : ℕ) :
      |info (word x k) - k*h| ≤ costError k x := by
    exact (abs_sub_le _ (sum x k) _).trans (by
      rw [costError,add_comm _ (2*log 2)]
      exact add_le_add (hx.surprise k) le_rfl)
  have h₂ : |-log (mass (sample k l p i)) - ((k:ℝ)+l)*h| ≤ penalty k l i p := by
    rw [mass,log_mul (mass_pos _).ne' (mass_pos _).ne',neg_add,add_mul,add_sub_add_comm]
    exact (abs_add_le ..).trans
      (add_le_add (h₁ (hp.1.iter i) k) (h₁ (hp.2.iter i) l))
  rw [target]
  apply (abs_min_sub_min_le_max ..).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  exact h₂

theorem under {x p n : ℝ} (hx : 1 ≤ x) (hp : 0 < p) (hn : 0 < n) :
    log n - log x - min (-log p) (log n) ≤ n * (p/x) := by
  have hx' := one_pos.trans_le hx
  rcases le_total (-log p) (log n) with h₁|h₁
  · rw [min_eq_left h₁,← mul_div_assoc]
    have ht := log_le_sub_one_of_pos (show 0 < n*p/x by positivity)
    rw [log_div (by positivity) hx'.ne',log_mul hn.ne' hp.ne'] at ht
    linarith
  rw [min_eq_right h₁]
  linarith only [log_nonneg hx,show 0 ≤ n * (p/x) by positivity]

theorem excess (hn : 0 < N) {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (w : Window k l) :
    min (-log (mass w)) (log N) - (log N-log x) ≤ log b + (x * weight N w)/b := by
  have hp := positive w
  have ha : (0:ℝ) < N := by positivity
  have hw : 0 < weight N w := lt_min one_pos (by positivity)
  have ht := log_le_sub_one_of_pos (div_pos (mul_pos hx hw) hb)
  rw [log_div (by positivity) hb.ne',log_mul hx.ne' hw.ne'] at ht
  rcases le_total 1 (1/(N*mass w)) with h₁|h₁
  · rw [weight,min_eq_left h₁,log_one] at ht
    rw [weight,min_eq_left h₁]
    linarith only [ht,min_le_right (-log (mass w)) (log N)]
  rw [weight,min_eq_right h₁,one_div,log_inv,log_mul ha.ne' hp.ne'] at ht
  rw [weight,min_eq_right h₁,one_div]
  linarith only [ht,min_le_left (-log (mass w)) (log N)]

theorem mass_charge (N : ℕ) (f : ℕ → Window k l) :
    (∑ i ∈ Finset.range N, mass (f i) / visits N f (f i)) ≤ 1 := by
  let s := (Finset.range N).image f
  have he (i : ℕ) (hi : i ∈ Finset.range N) :
      mass (f i) = ∑ w ∈ s, mass w * hit w (f i) := by
    rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_image_of_mem f hi)]
    · simp [hit]
    exact fun w _ hw => by simp [hit,hw]
  have hs : (∑ w ∈ s, mass w) ≤ 1 :=
    ((masses k l).summable.sum_le_tsum s fun w _ => (positive w).le).trans_eq
      (masses k l).tsum_eq
  refine le_trans ?_ hs
  calc
    _ = ∑ i ∈ Finset.range N, ∑ w ∈ s, mass w*(hit w (f i)/visits N f (f i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i hi,Finset.sum_div]
      simp only [mul_div_assoc]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro w _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (positive _).le (one_charge ..)

def bound (k l m i N : ℕ) (p : Pair) :=
  penalty k l i p + log (256+2*m) + ratio N k l i p / (256+2*m)

theorem bound_mean (hk : k ≤ m) (hl : l ≤ m) (hn : 0 < N) (i : ℕ) :
    Integrable (bound k l m i N) invariant ∧
    (∫ p, bound k l m i N p ∂invariant) ≤
      meanError k + meanError l + log (256+2*m) + 1 := by
  obtain ⟨hi,he⟩ := penalty_mean k l i
  have hr := (ratio_int N k l i).div_const (256+2*(m:ℝ))
  refine ⟨(hi.add (integrable_const _)).add hr,?_⟩
  unfold bound
  erw [integral_add (hi.add (integrable_const _)) hr,integral_add hi (integrable_const _),
    he,integral_const,probReal_univ,one_smul,integral_div]
  exact add_le_add le_rfl (div_le_one_of_le₀ (match_bound hk hl hn i) (by positivity))

theorem single_error {p : Pair} (hp : Valid p) (hi : i < N) (k l m : ℕ) :
    |surprise N (sample k l p) i - target N k l| ≤
      bound k l m i N p + N*(mass (sample k l p i)/visits N (sample k l p) (sample k l p i)) := by
  have hf := visits_one hi (sample k l p)
  have ha := visits_pos hi (sample k l p)
  have ht := Nat.zero_le i |>.trans_lt hi
  have h₁ := under hf (positive (sample k l p i)) (show (0:ℝ) < N by positivity)
  have h₂ := excess ht ha (show 0 < 256 + 2*(m:ℝ) by positivity) (sample k l p i)
  have h₃ := abs_le.mp (typical_cost hp k l i N)
  have h₄ := log_nonneg (show 1 ≤ 256 + 2*(m:ℝ) by linarith)
  let w := sample k l p i
  have h₅ : 0 ≤ visits N (sample k l p) w * weight N w / (256+2*m) :=
    div_nonneg (mul_nonneg ha.le (weight_mem ..).1) (by positivity)
  rw [surprise,bound,ratio,abs_le]
  constructor
  · linarith only [h₂,h₃.1,show 0 ≤ N*(mass w/visits N (sample k l p) w) from
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (positive w).le ha.le)]
  linarith only [h₁,h₃.2,h₄,h₅]

theorem sample_error {p : Pair} (hp : Valid p) (N k l m : ℕ) :
    |total N (sample k l p) - N*target N k l| ≤
      (∑ i ∈ Finset.range N, bound k l m i N p) + N := by
  have he : (N:ℝ)*target N k l = ∑ _i ∈ Finset.range N, target N k l := by simp
  rw [total,he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i hi =>
    single_error hp (Finset.mem_range.mp hi) k l m).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) (mass_charge ..))

/-- Estimate the expectation of empirical entropy, including at the
threshold where only order one recurrence per block is expected. -/
theorem expected (hk : k ≤ m) (hl : l ≤ m) (hn : 0 < N) :
    |(∫ p, total N (sample k l p) ∂invariant) - N*target N k l| ≤
      N*(meanError k + meanError l + log (256+2*m) + 2) := by
  have hi := total_int N k l
  let B (i : ℕ) := bound k l m i N
  have hb (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (B i) invariant :=
    (bound_mean hk hl hn i).1
  have ht : Integrable (fun p => ∑ i ∈ Finset.range N, B i p) invariant :=
    integrable_finsetSum _ hb
  have he : (∫ _ : Pair, (N:ℝ)*target N k l ∂invariant) = N*target N k l := by simp
  rw [← he,← integral_sub hi (integrable_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hi.sub (integrable_const _)).norm (ht.add (integrable_const (N:ℝ))) ?_).trans ?_)
  · filter_upwards [valid_inv] with p hp
    rw [Real.norm_eq_abs]
    exact sample_error hp N k l m
  erw [integral_add ht (integrable_const _),integral_finsetSum _ hb,integral_const,
    probReal_univ,one_smul]
  refine (add_le_add (Finset.sum_le_sum (s := Finset.range N) fun i _ =>
    (bound_mean hk hl hn i).2) le_rfl).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end
end Tidal.Sampling
