import Tidal.Crossover.Weight

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

open Subsequence (share cost cancellation cost_range price price_range)

variable {x y δ : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {k n : ℕ}

theorem erase_prefix (h : Bits x y k) (n : ℕ) :
    cost n (x,y) = cost (n-k) (shifted x y k) := by
  rcases le_total k n with h'|h'
  · simpa only [shifted,Nat.add_sub_of_le h'] using cancellation (x := x) (y := y) h (n-k)
  have hz (p : Pair) : cost 0 p = 0 := le_antisymm (by simpa using (cost_range 0 p).2)
    (cost_range 0 p).1
  rw [Nat.sub_eq_zero_of_le h',hz]
  simpa only [add_zero,hz] using cancellation (n := n) (x := x) (y := y)
    (fun i hi => h i (hi.trans_le h')) 0

theorem Track.price_tail (h : Track x Y D) (j : ℕ) :
    ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n ≥ span B (depth x ε),
      |share n (shifted x (Y ε) (depth x ε))-price| ≤ tol j := by
  obtain ⟨η,hη,B,hB,hf⟩ := h.blocks j
  refine ⟨B,hB,?_⟩
  filter_upwards [hf] with ε he n hn
  exact (he (entire _ n) hn rfl
    (by rw [entire_holes]; exact mul_nonneg hη.le (Nat.cast_nonneg _))).erased

theorem Track.erase_bound (h : Track x Y D) (hd : 0 < δ) :
    ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ,
      let l := n-depth x ε
      |cost n (x,Y ε)-price*l| ≤ δ*l+span B (depth x ε) := by
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hd).exists
  obtain ⟨B,hB,hb⟩ := h.price_tail j
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,h.common] with ε he ha n
  have hc : Bits x (Y ε) (depth x ε) := fun i hi => ha.2 i (by omega)
  rw [erase_prefix hc n]
  let l := n-depth x ε
  let p := shifted x (Y ε) (depth x ε)
  rcases le_or_gt l (span B (depth x ε)) with hl|hl
  · have hu := cost_range l p
    have hm := mul_le_mul_of_nonneg_right price_range.2 (Nat.cast_nonneg l)
    have hv := mul_nonneg price_range.1 (Nat.cast_nonneg l)
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hm,hv,Nat.cast_le (α := ℝ) |>.mpr hl,
      mul_nonneg hd.le (Nat.cast_nonneg l)]
  have hp : 0 < (l:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hl
  have hu := (he l hl.le).trans (show tol j ≤ δ from hj)
  rw [share,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (l:ℝ) price] at hu
  exact hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- The smallest deletion fraction needed for *exact* agreement,
uniform in all positive stopping lengths. -/
theorem Track.erasure (h : Track x Y D) :
    TendstoUniformlyOn (fun ε n => share n (x,Y ε) - price*(2*ramp (horizon ε) n))
      (fun _ => 0) (𝓝[D] 0) (Ioi 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hd => ?_
  let d := δ/4
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨B,hB,hb⟩ := h.erase_bound hp
  have hl := nhdsWithin_mono 0 h.positive
  have hk := (depth_top x).mono_left hl
  filter_upwards [hb,hk.eventually ((span_small hB.le).eventually_le_const hp),
    hk.eventually (eventually_gt_atTop 0),
    (horizon_top.mono_left hl).eventually (eventually_ge_atTop 0),
    (Metric.tendsto_nhds.mp h.base.ratio _ hp).filter_mono hl,h.common]
    with ε he hs hu hv hw ha n hn
  let k := depth x ε
  have hn' : 0 < n := hn
  have hN : 0 < (n:ℝ) := by positivity
  have ht : |share n (x,Y ε)-price*weight k n| ≤ 2*d := by
    rw [share,weight,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hN,div_le_iff₀ hN]
    rcases le_total n k with h'|h'
    · have hc : Bits x (Y ε) k := fun i hi => ha.2 i (Nat.lt_succ_of_lt hi)
      rw [erase_prefix hc,Nat.sub_eq_zero_of_le h']
      simp [Subsequence.cost,Subsequence.erased]
      positivity
    have hm := (div_le_iff₀ (by positivity : 0 < (depth x ε:ℝ))).mp hs
    apply (he n).trans
    linarith only [hm,mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h') hp.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le n k)) hp.le]
  rw [Real.dist_eq,zero_sub,abs_neg]
  refine (abs_sub_le _ (price*weight k n) _).trans_lt ?_
  rw [weight_ramp _ hn',← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg price_range.1,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.dist_eq] at hw
  rw [weight_ramp _ hn'] at ht
  have hi := (ramp_move hu hv hn').trans (div_le_div_of_nonneg_right hw.le zero_le_two)
  have hj := mul_le_of_le_one_left (by positivity : 0 ≤ 2*|ramp k n-ramp (horizon ε) n|) price_range.2
  linarith only [ht,hi,hj,show 4*d = δ by unfold d; ring,hp]

/-- Starting at the first unequal bit costs only a logarithmic
additive allowance. The common prefix cancels exactly. -/
theorem Track.after_first (h : Track x Y D) (hd : 0 < δ) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ,
      |cost (gap x (Y ε)+n) (x,Y ε)-price*n| ≤ δ*n+K*log (m ε) := by
  obtain ⟨B,hB,hb⟩ := h.erase_bound hd
  obtain ⟨A,hA,ha⟩ := h.locate
  refine ⟨(δ+1)*(2*A+1)+(2*B+1),by positivity,?_⟩
  filter_upwards [hb,ha,h.base.logs.filter_mono (nhdsWithin_mono _ h.positive)]
    with ε he hh hv n
  let k := depth x ε
  let g := gap x (Y ε)
  have bound (C : ℝ) (hC : 0 < C) : (span C k:ℝ) ≤ (2*C+1)*log (m ε) := by
    have hu := (span_bounds hC.le k).2
    linarith only [hu,hv.1,mul_le_mul_of_nonneg_left hv.2 hC.le]
  have hi : (g:ℝ)-k ≤ (2*A+1)*log (m ε) := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr hh.1.2
    rw [Nat.cast_add] at hu
    linarith only [hu,bound A hA]
  have hk : k ≤ g := hh.1.1
  have h₀ := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hk)
  have ht := he (g+n)
  dsimp only at ht
  rw [Nat.cast_sub (hk.trans (Nat.le_add_right g n)),Nat.cast_add] at ht
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,hi,bound B hB,
    mul_le_mul_of_nonneg_left hi hd.le,mul_nonneg price_range.1 h₀,
    mul_le_mul_of_nonneg_right price_range.2 h₀]

end
end Tidal.Crossover
