import Tidal.Crossover.Transfer

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Uniformity in the record length, including lengths much shorter
or much longer than the prediction horizon. -/

def horizon (ε : ℝ) := m ε/h
def ramp (t : ℝ) (n : ℕ) := max (1-t/n) 0 / 2
def count (x y : ℝ) := diagSum mismatch (x,y)
def fraction (x y : ℝ) (n : ℕ) := count x y n/n

variable {x y t δ B : ℝ} {k n : ℕ}

theorem count_zero (ha : Bits x y k) (hn : n ≤ k) : count x y n = 0 := by
  unfold count diagSum
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (not_not.mpr (ha i ((Finset.mem_range.mp hi).trans_le hn)))

theorem count_add (ha : Bits x y k) (n : ℕ) :
    count x y (k+n) = diagSum mismatch (shifted x y k) n := by
  have he := count_zero ha le_rfl
  unfold count diagSum at he ⊢
  rw [Finset.sum_range_add,he,zero_add]
  exact Finset.sum_congr rfl fun i _ => by simp only [shifted,moves_add,Nat.add_comm]

theorem short_tail (p : Pair) (n : ℕ) : |diagSum error p n| ≤ n := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => error_test.bound (moves i i p))).trans_eq (by simp))

theorem fit_at_depth (hδ : 0 ≤ δ) (ha : Bits x y k)
    (hb : (span B k:ℝ) ≤ δ*k)
    (ht : ∀ j ≥ span B k, |diagSum error (shifted x y k) j| ≤ δ*j)
    (hn : 0 < n) : |fraction x y n - ramp k n| ≤ δ := by
  have hp : 0 < (n:ℝ) := by positivity
  rcases le_total n k with h|h
  · have he := one_le_div hp |>.mpr (Nat.cast_le.mpr h)
    rw [fraction,count_zero ha h,zero_div,ramp,max_eq_right (sub_nonpos.mpr he)]
    simpa using hδ
  have he := div_le_one hp |>.mpr (Nat.cast_le.mpr h)
  have hl : |diagSum error (shifted x y k) (n-k)| ≤ δ*n := by
    rcases le_total (n-k) (span B k) with h'|h'
    · exact ((short_tail ..).trans (Nat.cast_le.mpr h')).trans
        (hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hδ))
    exact (ht _ h').trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) hδ)
  rw [sum_error,← count_add ha,Nat.add_sub_of_le h,Nat.cast_sub h] at hl
  rw [fraction,ramp,max_eq_left (sub_nonneg.mpr he),
    show count x y n/n-(1-(k:ℝ)/n)/2 =
      (count x y n-((n:ℝ)-k)/2)/n by field_simp,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hl

theorem ramp_move (hk : 0 < k) (ht : 0 ≤ t) (hn : 0 < n) :
    |ramp k n-ramp t n| ≤ |t/k-1|/2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hq : 0 < (k:ℝ) := by positivity
  unfold ramp
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_div_iff_of_pos_right
    (by norm_num : (0:ℝ)<2)]
  rcases le_total n k with h|h
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr h))),
      zero_sub,abs_neg,abs_of_nonneg (le_max_right ..)]
    refine max_le ?_ (abs_nonneg _)
    have hu := div_le_div_of_nonneg_left ht hp (Nat.cast_le.mpr h)
    linarith only [hu,neg_le_abs (t/(k:ℝ)-1)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hp,show t/(k:ℝ)-1 = (t-k)/k by field_simp]
  rw [abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hq (Nat.cast_le.mpr h)

variable {Y : ℝ → ℝ} {D : Set ℝ}

theorem Base.ratio (hx : Base x) :
    Tendsto (fun ε => horizon ε / depth x ε) (𝓝[>] 0) (𝓝 1) := by
  simpa only [inv_div,inv_one,horizon] using hx.asymptotic.inv₀ one_ne_zero

theorem horizon_top : Tendsto horizon (𝓝[>] 0) atTop :=
  m_top.atTop_div_const hpos

theorem Track.uniform (ht : Track x Y D) :
    TendstoUniformlyOn (fun ε N => fraction x (Y ε) N - ramp (horizon ε) N)
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (half_pos hδ)).exists
  obtain ⟨B,hB,hb⟩ := ht.tail j
  have hle := nhdsWithin_mono 0 ht.positive
  have hk := (depth_top x).mono_left hle
  filter_upwards [ht.common,hb,hk.eventually ((span_small hB.le).eventually_le_const (tol_pos j)),
    hk.eventually (eventually_gt_atTop 0),horizon_top.eventually (eventually_ge_atTop 0) |>.filter_mono hle,
    (Metric.tendsto_nhds.mp ht.base.ratio δ hδ).filter_mono hle] with ε ha h1 h2 h3 h4 h5 n hn
  have hu := fit_at_depth (k := depth x ε) (tol_pos j).le
    (fun _ h => ha.2 _ (Nat.lt_succ_of_lt h)) ((div_le_iff₀
      (show (0:ℝ) < depth x ε by positivity)).mp h2) h1 (show 0 < n from hn)
  have hv := ramp_move h3 h4 (show 0 < n from hn)
  rw [Real.dist_eq] at h5
  rw [Real.dist_eq,zero_sub,abs_neg]
  refine (abs_sub_le _ (ramp (depth x ε) n) _).trans_lt ?_
  change tol j < δ/2 at hj
  linarith

variable {ι : Type*} {l : Filter ι} {e : ι → ℝ} {N M : ι → ℕ} {u v : ℝ}

theorem Track.initial (ht : Track x Y D) (he : Tendsto e l (𝓝[D] 0))
    (hr : Tendsto (fun i => N i/horizon (e i)) l (𝓝 u)) (hu : u < 1) :
    ∀ᶠ i in l, Bits x (Y (e i)) (N i) := by
  have hp := he.mono_right (nhdsWithin_mono _ ht.positive)
  filter_upwards [he.eventually ht.common,
    hr.eventually_lt (ht.base.asymptotic.comp hp) hu,
    (horizon_top.comp hp).eventually (eventually_gt_atTop 0)] with i hi hn ha
  have hk : N i < depth x (e i) := Nat.cast_lt (α := ℝ) |>.mp
    ((div_lt_div_iff_of_pos_right (show 0 < horizon (e i) from ha)).mp hn)
  exact fun _ hj => hi.2 _ (by omega)

theorem Track.running (ht : Track x Y D) (he : Tendsto e l (𝓝[D] 0))
    (hr : Tendsto (fun i => N i/horizon (e i)) l (𝓝 u)) (hu : 0 < u) :
    Tendsto (fun i => fraction x (Y (e i)) (N i)) l (𝓝 (max (1-1/u) 0 / 2)) := by
  have hn : ∀ᶠ i in l, N i ∈ Ioi 0 := by
    filter_upwards [hr.eventually_const_lt hu] with i hi
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hf : Tendsto (fun i => fraction x (Y (e i)) (N i)-ramp (horizon (e i)) (N i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [he.eventually (Metric.tendstoUniformlyOn_iff.mp ht.uniform δ hδ),hn] with i hi h
    rw [dist_comm]
    exact hi _ h
  have hg := (((hr.inv₀ hu.ne').const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))).div_const 2
  simpa only [zero_add,one_div,inv_div,ramp,sub_add_cancel] using hf.add hg

def scaled (u : ℝ) := max (u-1) 0 / 2

theorem Track.accumulated (ht : Track x Y D) (he : Tendsto e l (𝓝[D] 0))
    (hr : Tendsto (fun i => N i/horizon (e i)) l (𝓝 u)) :
    Tendsto (fun i => count x (Y (e i)) (N i)/horizon (e i)) l (𝓝 (scaled u)) := by
  by_cases hu : u < 1
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [ht.initial he hr hu] with i hi
    simp [count_zero hi le_rfl,scaled,max_eq_right (sub_nonpos.mpr hu.le)]
  have hpu : 0 < u := by linarith
  have hv := (ht.running he hr hpu).mul hr
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one hpu).mpr (not_lt.mp hu))),
    show (1-1/u)/2*u = scaled u by
      rw [scaled,max_eq_left (sub_nonneg.mpr (not_lt.mp hu))]
      field_simp] at hv
  apply hv.congr'
  filter_upwards [hr.eventually_const_lt hpu] with i hi
  have hn : (N i:ℝ) ≠ 0 := fun h => by simp [h] at hi
  unfold fraction
  rw [div_mul_div_cancel₀ hn]

theorem Track.window (ht : Track x Y D) (he : Tendsto e l (𝓝[D] 0))
    (hr : Tendsto (fun i => N i/horizon (e i)) l (𝓝 u))
    (hs : Tendsto (fun i => M i/horizon (e i)) l (𝓝 v)) (hu : u < v) :
    Tendsto (fun i => (count x (Y (e i)) (M i)-count x (Y (e i)) (N i))/((M i:ℝ)-N i))
      l (𝓝 ((scaled v-scaled u)/(v-u))) := by
  have hh := ((ht.accumulated he hs).sub (ht.accumulated he hr)).div (hs.sub hr)
    (sub_pos.mpr hu).ne'
  apply hh.congr'
  filter_upwards [(horizon_top.comp (he.mono_right (nhdsWithin_mono _ ht.positive))).eventually
    (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply,Function.comp_apply] at hi ⊢
  rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (ne_of_gt hi)]

end
end Tidal.Crossover
