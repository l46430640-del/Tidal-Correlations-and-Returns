import Tidal.Assembly.Joint
import Tidal.Alternation.Overlap

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section

variable {δ d C σ ρ : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {f : ℕ → ℕ → ℝ} {w k R : ℕ}

theorem Aligned.bounds (h : N.Aligned f) (hu : N.Joint) (hl : N.Obstruction)
    (hp : 0 < volume S) (hR : 1 < R) (hρ : ρ ∈ Ioo (0:ℝ) (1/2))
    (hk : 6/5*Spelling.peak k ≤ ρ) :
    (N.feasible R w ρ).Nonempty ∧ N.cost R w ρ ∈ Icc (2*w+2:ℝ) (2*w+2*k) := by
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Spelling.empty] at hk
    linarith only [hk,hρ.2]
  have ha : (N.feasible R w ρ).Nonempty :=
    ⟨_,hu.feasible hR hk' hk (lt_add_one (2*((w:ℝ)+k)))⟩
  have hb : ∀ c ∈ N.feasible R w ρ, 2*(w:ℝ)+2 ≤ c := by
    intro c hc
    linarith only [h.strict hl hp hR hρ hc]
  refine ⟨ha,le_csInf ha hb,?_⟩
  by_contra! he
  obtain ⟨c,hc,hc'⟩ := exists_between he
  exact hc'.not_ge (csInf_le ⟨_,hb⟩ (hu.feasible hR hk' hk (by linarith only [hc])))

/-- Infimum over all causal strategies, in units of log log m on top
of 2 log m, allowing any fixed additive offset. At each fixed failure
tolerance below one half, the large-warning slope is exactly two. -/
def Slope (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ ρ ∈ Ioo (0:ℝ) (1/2),
    (∀ k : ℕ, 6/5*Spelling.peak k ≤ ρ → ∀ w : ℕ,
      (N.feasible R w ρ).Nonempty ∧ N.cost R w ρ ∈ Icc (2*w+2:ℝ) (2*w+2*k)) ∧
    (∀ s : ℕ, ρ < 249/500*Spelling.peak s → ∀ w : ℕ,
      2*((w:ℝ)+s+1) ≤ N.cost R w ρ) ∧
    Tendsto (fun w => N.cost R w ρ/(w:ℝ)) atTop (𝓝 2)

theorem Aligned.slope (h : N.Aligned f) (hu : N.Joint) (hl : N.Obstruction) (hd : N.ExactLoss)
    (hp : 0 < volume S) : N.Slope := by
  intro R hR ρ hρ
  have he {k w : ℕ} := h.bounds (k := k) (w := w) hu hl hp hR hρ
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (13/20)^2) (by norm_num : (13/20:ℝ)^2 < 1)).const_mul 12
  rw [mul_zero] at hv
  obtain ⟨k,hk⟩ := (hv.eventually_le_const hρ.1).exists
  have hk : 6/5*Spelling.peak k ≤ ρ := by linarith only [hk,(Spelling.sharp_bounds k).2,Spelling.peak_pos k]
  refine ⟨fun _ hk _ => he hk,?_,?_⟩
  · intro s hs w
    exact le_csInf (he (w := w) hk).1 fun _ hc => (h.surcharge hd hp hR ⟨hρ.1,hs⟩ hc).le
  have hh (c : ℝ) : Tendsto (fun w : ℕ => 2+c/(w:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh 0) (hh (2*k))
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have ha : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
    rw [le_div_iff₀ ha,zero_div,add_zero]
    linarith only [(he (w := w) hk).2.1]
  filter_upwards [eventually_ge_atTop 1] with w hw
  have ha : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  rw [div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
  linarith only [(he (w := w) hk).2.2]

theorem sixth : 6/5*Spelling.peak 6 < 1/100 := by
  have hh := (Alternation.calibrated 6).2
  rw [mul_comm (-Spelling.rate),exp_nat_mul] at hh
  have hu := pow_le_pow_left₀ (exp_pos _).le Alternation.exponent.2 6
  linarith only [hh,hu]

theorem fourth : 1/100 < 249/500*Spelling.peak 4 := by
  have hh := (Alternation.calibrated 4).1
  rw [mul_comm (-Spelling.rate),exp_nat_mul] at hh
  have hn := pow_le_pow_left₀ (by norm_num) Alternation.exponent.1 4
  linarith only [hh,hn]

theorem Slope.percent (h : N.Slope) (hR : 1 < R) (w : ℕ) :
    N.cost R w (1/100) ∈ Icc (2*w+10:ℝ) (2*w+12) := by
  have hh := h R hR _ (by constructor <;> norm_num : (1/100:ℝ) ∈ Ioo 0 (1/2))
  have hu := (hh.1 6 sixth.le w).2.2
  have hd := hh.2.1 4 fourth w
  norm_num at hu hd
  constructor <;> linarith only [hu,hd]

end
end Tidal.Letter.Assembly
