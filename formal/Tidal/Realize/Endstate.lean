import Tidal.Realize.Local
import Tidal.Endpoint.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Realize
noncomputable section
open scoped NNReal

open Bounds Strip Jets Singular
variable {α : Type*} {s : Scale α} {A : α → ℝ} {m k : ℕ} {δ G : ℝ}
variable {d : α → Vector m}
variable {u : α × ℝ → Domain m → State} {Q : α × ℝ → Domain m → ℂ} {π : α → Params m}
variable {h : Input s A d δ G}
open LocalWave (Wave onRay)

def terminalData (d : α → Vector m) (A : α → ℝ) :=
  ((family d).start A m).adjust

def param (d : α → Vector m) (A : α → ℝ) (π : α → Params m) (i : α) (x : ℝ) :=
  ((terminalData d A).g i (x,π i)).re / 2

def terminalDensity (d : α → Vector m) (A : α → ℝ) (π : α → Params m) (i : α) (x : ℝ) :=
  Real.exp ((terminalData d A).l i (x,π i)).re

def goal (v : Vector m) := (v (pick m .w 0) - m)/2

namespace Solved
variable (q : Solved h u Q π)
include q

theorem close (k : ℝ) : ∀ᶠ z in (s.space ℝ).l,
    |param d A π z.1 z.2 - goal (d z.1)| ≤ s.size k z.1 := by
  have hf : Tame s (terminalData d A).g := h.start.central.g.tame
  filter_upwards [(real_axis q.small h.late).tends.eventually (hf.variation k),
    Scale.lift ℝ (h.center .w)] with z hz hw
  have hm := (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_re] at hm
  have he : ((terminalData d A).g z.1 0).re = d z.1 (pick m .w 0) - m := by
    change ((Track.Data.leg (family d) A m).r z.1 0).re = _
    rw [Track.Data.rate,Complex.sub_re,Complex.natCast_re]
    exact congrArg (fun v : ℂ => v.re - m) hw
  change |((terminalData d A).g z.1 (z.2,π z.1)).re - ((terminalData d A).g z.1 0).re| ≤ _ at hm
  rw [he] at hm
  rw [param,goal,← sub_div,abs_div]
  norm_num
  linarith [s.pos k z.1]

theorem final_speed : ∀ᶠ z in (s.space ℝ).l,
    2 + δ/2 < 2*param d A π z.1 z.2 := by
  have hp := h.margin
  filter_upwards [q.close (-1),Scale.lift ℝ h.gap,
    Scale.lift ℝ ((s.shrinks zero_lt_one).eventually
      (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity)))] with z hz hg hs
  unfold goal at hz
  linarith [(abs_le.mp hz).1,hg.1]

theorem limit (c : α → ℝ) :
    ∀ᶠ z in (s.space ℝ).l,
      (onRay u Q π c z.1).Limit z.2 (2*param d A π z.1 z.2)
        (terminalDensity d A π z.1 z.2) (c z.1) := by
  simp only [param,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  exact LocalWave.physical_limit q.solution.terminal (real_axis q.small h.late) q.real c

theorem regular :
    ∀ᶠ z in (s.space ℝ).l, ContinuousAt (param d A π z.1) z.2 ∧
      ContinuousAt (terminalDensity d A π z.1) z.2 := by
  have hp := real_axis q.small h.late
  filter_upwards [base_continuous hp h.start.central.g.tame,
    base_continuous hp h.start.central.l.tame] with z hg hl
  exact ⟨(Complex.continuous_re.continuousAt.comp hg).div_const 2,
    (Complex.continuous_re.continuousAt.comp hl).rexp⟩

end Solved

end
end Tidal.Realize
