import Tidal.Belt.Reach

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

namespace Central
variable (h : Central a i t C)
include h

theorem cool : logTwist a.o t ≤ -(3*Xi (a.T i)/4) := by
  have hs := a.starts i
  have hz := (a.chain i).left
  have hh := (h.tail.rough _ hs).crossing hz
  have h₀ : State.h (State.chart a.o (a.z i)) ≤ 1 := by
    rw [Flux.chart_h hs]; exact h.tail.energy _ hs
  have hp := small_at_zero hz hh h₀
  have hf : State.φ (State.chart a.o (a.z i)) = a.o.φ (a.z i) := exp_log (a.o.φpos hs)
  rw [hf] at hp
  change a.o.φ (a.z i) ≤ 4*exp (-Xi (a.T i)) at hp
  have he := log_le_log (a.o.φpos hs) hp
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  obtain ⟨u,hu,hd⟩ := mean (t := a.z i) (u := t)
    (fun _ hx => dlogTwist (active (h.segment hx).arc))
  have ht := active (h.segment hu).arc
  have h1 : |4*a.o.n u-2*a.o.h u| ≤ 4*a.H i := by
    rw [abs_le]
    constructor <;> linarith only [a.o.npos ht,a.o.n_lt ht,((h.segment hu).bounds (h.past h.safe hu)).2]
  have h2 := congrArg abs hd
  simp only [abs_mul] at h2
  have hl : logTwist a.o (a.z i) ≤ log 4 + -Xi (a.T i) := he
  linarith only [h2,hl,h.lag h.safe,h.high,le_abs_self (logTwist a.o t-logTwist a.o (a.z i)),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-a.z i))]

theorem start : Start a.o (Xi (a.T i)) t :=
  ⟨active h.arc,h.pos,by linarith only [h.scale,h.safe,h.pos],
    by linarith only [h.radius,h.pos],h.cool⟩

theorem offset : |a.o.T t-a.T i| ≤ Xi (a.T i)/16 := h.clock h.safe

theorem physical (hk : 4*|κ| ≤ a.T i) (ht : 4 < a.T i) :
    Xi (a.o.T t+κ) ≤ 8*Xi (a.T i) := by
  apply compare_area ht <;> linarith only [(abs_le.mp h.offset).1,(abs_le.mp h.offset).2,
    h.scale,hk,le_abs_self κ,neg_le_abs κ,h.pos]

end Central

end
end Tidal.Belt
