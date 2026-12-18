import Tidal.Assembly.Trim
import Tidal.Budget.Physical
import Tidal.Budget.Tune

open Set Filter Topology Real
namespace Tidal
noncomputable section
open BianchiIX Entropy MeasureTheory Crossover

namespace Budget

variable {L : ℝ → ℝ}

theorem warning_limit (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => stride (1/factor L m) m) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' _ (.of_forall fun m => ?_) (warning_top hL)
  change warning L m ≤ (stride (1/factor L m) m:ℝ)
  rw [stride,one_div,inv_mul_eq_div]
  exact Nat.le_ceil _

theorem probes {t : ℝ} (ht : 0 < t) :
    limit (price t) (1/t) = ⌈8*t+512*log t⌉₊ := by
  unfold limit price
  congr 1
  field_simp
  ring

theorem few (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => (1+(limit (price (factor L m)) (1/factor L m):ℝ))/log m)
      atTop (𝓝 0) := by
  have ht := (warning_top hL).inv_tendsto_atTop.const_mul 522
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with m hm
    exact div_nonneg (by positivity) hm.le
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with m hm
  have hf : 1 < factor L m := Resolution.count_gt _
  have hp := zero_lt_one.trans hf
  have hl := log_pos hf
  simp only [Pi.inv_apply]
  rw [warning,inv_div,← mul_div_assoc,probes hp]
  apply div_le_div_of_nonneg_right _ hm.le
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 8*factor L m+512*log (factor L m) by
    positivity),log_le_sub_one_of_pos hp,hf]

end Budget

namespace Letter.Assembly
open Budget (Protocol price factor warning)

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- Within any diverging multiple of the second logarithm above the
critical cost, both indices are predictable at a diverging lead. -/
def Threshold (N : Assembly δ d C σ u S) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ L : ℝ → ℝ, Tendsto L atTop atTop →
    ∃ U ⊆ N.changes a, MeasurableSet U ∧ RightFull U ∧
    ∀ b B, ∀ η > 0, ∀ᶠ ε in 𝓝[U] 0, let v := factor (fun m => L m-1) (m ε)
      price v*log (m ε) ≤ 2*log (m ε)+L (m ε)*log (log (m ε))+b ∧
      ∃ T, Protocol (u 0) C (Data.margin d) B η
        (Selection.record u l) (Selection.record u (N.rate a ε)) ε (price v) (1/v) T

theorem Aligned.threshold (h : N.Aligned w) (hg : N.Lag) (hm : MeasurableSet S)
    (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u) :
    N.Threshold := by
  filter_upwards [Budget.pieces hf hs hm,ae_restrict_mem hm] with l hl he
  let a : S := ⟨l,he⟩
  obtain ⟨V,hV,hv,hd,h₃⟩ := hl _ (h.full a).1 (h.full a).2.2
  refine ⟨he,fun L hL => ?_⟩
  let F m := L m-1
  have hF : Tendsto F atTop atTop := tendsto_atTop.2 fun x =>
    (hL.eventually (eventually_ge_atTop (x+1))).mono fun _ h => le_sub_iff_add_le.mpr h
  obtain ⟨U,hu,h₁,h₂,hg⟩ := hg.trim hV hv hd (Budget.warning_top hF)
  have hU := hu.trans hV
  have ht := m_top.mono_left (nhdsWithin_mono 0 (hU.trans (N.model 0 a).selection.law.positive))
  refine ⟨U,hU,h₁,h₂,fun b B η hη => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (h₃.protocol hV (N.model 0 a) B hη).filter_mono (nhdsWithin_mono 0 hu),
    ht.eventually (Budget.affordable hF),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually (eventually_ge_atTop (-b))]
    with ε he hε hcost hb
  refine ⟨hcost.2.2.trans ?_,hε (Budget.tune (m ε) (Budget.allowance F (m ε))) hcost.1 ?_ _ le_rfl hcost.2.1⟩
  · simp only [Function.comp_apply] at hb
    unfold F
    linarith only [hb]
  rw [Budget.stride,one_div,inv_mul_eq_div]
  exact hg _ he

end Letter.Assembly
end
end Tidal
