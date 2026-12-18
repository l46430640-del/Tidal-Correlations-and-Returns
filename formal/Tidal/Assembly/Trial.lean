import Tidal.Assembly.Ambiguity
import Tidal.Rival.Collision

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open Rival (Trial)

variable {δ d C σ η : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ}

theorem Aligned.trials (h : N.Aligned w) (hc : N.Precision) (l : S) (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[N.changes l] 0,
      Trial (u 0) C (Data.margin d) B η σ ε
        (Selection.record u l) (Selection.record u (N.rate l ε)) := by
  have h₀ := N.forecast l B hη
  obtain ⟨H,_,ha⟩ := h₀.known
  obtain ⟨_,_,hw⟩ := h₀.window
  have hm := m_top.mono_left (nhdsWithin_mono 0 (h.full l).2.1)
  filter_upwards [self_mem_nhdsWithin,hw,ha (max H 2) (le_max_left ..),
    hm.eventually (eventually_ge_atTop 1)] with ε he hv ht hm'
  have hp : 0 < ε := (h.full l).2.1 he
  have ho : l.val < (N.rate l ε).val := by rw [N.rate_mem he]; linarith
  have hd := hc.chart.bounds (N.rate l ε).2 l.2
  rw [abs_sub_comm l.val,N.rate_mem he,add_sub_cancel_left,abs_of_pos hp,
    ← N.rate_mem he] at hd
  obtain ⟨hi,hg,hn,_⟩ := ht
  have hh := mul_le_mul_of_nonneg_right (le_max_right H 2) (log_nonneg hm')
  exact ⟨(N.model 0 l).selection.law.base,(N.model 0 (N.rate l ε)).selection.law.base,
    hc.chart.oriented l.2 (N.rate l ε).2 ho,hd.1,hd.2,hh.trans (Nat.ceil_le.mp
      (hi.le.trans (min_le_right ..))),hg,hn,fun a hu hl => (hv a hl hu).samples⟩

end
end Tidal.Letter.Assembly
