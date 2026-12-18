import Tidal.Assembly.Trim
import Tidal.Budget.Hidden
import Tidal.Budget.Physical

open Set Filter Topology Real
namespace Tidal
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover

namespace Budget

theorem power_error {ε : ℝ} (hm : 0 < m ε) (p : ℝ) :
    exp (-(p*log (m ε))) = (m ε)^(-p) := by
  rw [rpow_def_of_pos hm,mul_neg,mul_comm]

theorem small_error {ε : ℝ} (hm : 1 < m ε) (b : ℝ) :
    exp (-(2*Streak.level 1 ε+b)) = exp (-b)/(m ε*log (m ε))^2 := by
  have hp := zero_lt_one.trans hm
  have hq := log_pos hm
  rw [Streak.level,one_mul,← log_mul hp.ne' hq.ne',neg_add,add_comm,exp_add,
    exp_neg (2*_ : ℝ),two_mul,exp_add,exp_log (mul_pos hp hq),sq,div_eq_mul_inv]

end Budget

namespace Letter.Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

/-- A sharp exponent for resolving the two records. The upper protocol
needs only a bounded number of rounded pairs. The obstruction supplies
one common stream even if one samples at every calibrated mark. -/
def Frontier (N : Assembly δ d C σ u S) :=
  ∃ c : ℝ → ℝ, (∀ p > 2, 0 < c p) ∧
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∃ U ⊆ N.changes a, MeasurableSet U ∧ RightFull U ∧
    ∀ B, ∀ η > 0,
    (∀ p > 2, ∀ᶠ ε in 𝓝[U] 0, ∃ T, Budget.Protocol (u 0) C (Data.margin d) B η
      (Selection.record u l) (Selection.record u (N.rate a ε)) ε p (c p) T) ∧
    (∀ D, RightFull D → ∀ b : ℝ, ∀ v > 0, ∃ ε ∈ D ∩ U, ε ∈ Ioo (0:ℝ) v ∧
      Budget.Hidden (u 0) C (Data.margin d) B η
        (Selection.record u l) (Selection.record u (N.rate a ε)) ε b)

theorem Aligned.frontier (h : N.Aligned w) (hg : N.Lag) (hm : MeasurableSet S)
    (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u) :
    N.Frontier := by
  classical
  have hp := Budget.pieces hf hs hm
  let j p := if h : 2 < p then (Budget.choose_scale h).choose else 0
  let c p := 1/Resolution.count (j p)
  have hc p : 0 < c p := one_div_pos.mpr (zero_lt_one.trans (Resolution.count_gt _))
  refine ⟨c,fun p _ => hc p,?_⟩
  filter_upwards [hp,ae_restrict_mem hm,(Watch.restrict hf.fiber hs hm).pull Budget.jumps]
    with l hl he hj
  let a : S := ⟨l,he⟩
  obtain ⟨V,hV,hv,hd,h₃⟩ := hl _ (h.full a).1 (h.full a).2.2
  obtain ⟨U,hu,h₁,h₂,hg⟩ := hg.trim hV hv hd (tendsto_log_atTop.comp tendsto_log_atTop)
  have hU := hu.trans hV
  refine ⟨he,U,hU,h₁,h₂,fun B η hη => ⟨fun p hp => ?_,?_⟩⟩
  · have hh : Budget.price (Resolution.count (j p)) ≤ p := by
      simp only [j,dif_pos hp]
      exact (Budget.choose_scale hp).choose_spec
    have ht := m_top.mono_left (nhdsWithin_mono 0 (hU.trans (N.model 0 a).selection.law.positive))
    have hr := tendsto_log_atTop.comp ht
    filter_upwards [self_mem_nhdsWithin,
      (h₃.protocol hV (N.model 0 a) B hη).filter_mono (nhdsWithin_mono 0 hu),
      hr.eventually (eventually_ge_atTop (Resolution.count (j p))),
      hr.eventually (Selection.log_dominated 1 (Resolution.count (j p))),
      ht.eventually (Selection.log_dominated 1 p)] with ε he hε hlog hs hle
    rw [pow_one] at hs hle
    have hstep : ⌈log (log (m ε))⌉₊ ≤ Budget.stride (c p) (m ε) := by
      rw [Budget.stride,show c p = 1/Resolution.count (j p) from rfl,one_div,inv_mul_eq_div]
      exact Nat.ceil_mono ((le_div_iff₀' (zero_lt_one.trans (Resolution.count_gt _))).mpr hs)
    exact hε _ hlog ((hg _ he).trans (Nat.add_le_add_left hstep _)) p hh hle
  intro D hd b v hv
  obtain ⟨d,hd',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Streak.full_band (Streak.full_inter hd h₂))
  obtain ⟨r,hr,hr'⟩ := hj.hidden (N.model 0 a) B hη b _ (lt_min hv hd')
  obtain ⟨ε,hε,ht⟩ := hh (show r ∈ Ioo (0:ℝ) d from
    ⟨hr.1,hr.2.trans_le (min_le_right ..)⟩)
  exact ⟨ε,hε,⟨(half_pos hr.1).trans ht.1,ht.2.trans (hr.2.trans_le (min_le_left ..))⟩,
    hr' ε (hU hε.2) ht⟩

end Letter.Assembly
end
end Tidal
