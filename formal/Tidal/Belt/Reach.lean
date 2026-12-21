import Tidal.Belt.Freeze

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

theorem bounds (hl : 3*a.T i/4 ≤ a.o.T t) :
    a.v i ≤ 2*|a.o.p t| ∧ a.o.h t ≤ 2*a.H i := by
  obtain ⟨hp,hh⟩ := h.constant hl
  have hb := h.small
  have hv := a.vlt i
  rw [Train.v] at hb hv ⊢
  rw [abs_sub_comm] at hp
  exact ⟨by linarith only [hb,(abs_sub_abs_le_abs_sub ..).trans hp],
    by linarith only [hb,hv,(le_abs_self _).trans hh,abs_nonneg (a.o.p (a.z i))]⟩

theorem lag (hl : 3*a.T i/4 ≤ a.o.T t) :
    |t-a.z i| *a.H i ≤ Xi (a.T i)/32 := by
  obtain ⟨x,hx,he⟩ := mean (t := a.z i) (u := t)
    (fun x hx => (a.o.flow x (active (h.segment hx).arc)).hs)
  have hm := ((h.segment hx).bounds (h.past hl hx)).1
  rw [(a.chain i).left,sub_zero] at he
  have hv : |t-a.z i| *a.v i ≤ 2*|a.o.s t| := by
    rw [he,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hm (abs_nonneg (t-a.z i))]
  apply le_of_mul_le_mul_right _ (a.vpos i)
  linarith only [h.reach,mul_le_mul_of_nonneg_right hv ((a.vpos i).trans (a.vlt i)).le]

theorem clock (hl : 3*a.T i/4 ≤ a.o.T t) :
    |a.o.T t-a.T i| ≤ Xi (a.T i)/16 := by
  obtain ⟨x,hx,he⟩ := mean (t := a.z i) (u := t)
    (fun _ hx => a.o.dT (active (h.segment hx).arc))
  have hx' := active (h.segment hx).arc
  change |a.o.T t-a.o.T (a.z i)| ≤ Xi (a.T i)/16
  rw [he,abs_mul,abs_of_pos (a.o.npos hx')]
  have hh := (a.o.n_lt hx').le.trans ((h.segment hx).bounds (h.past hl hx)).2
  linarith only [h.lag hl,mul_le_mul_of_nonneg_left hh (abs_nonneg (t-a.z i))]

/-- The first point at which a quarter of the clock is lost would
still lie in the frozen part of the sweep. -/
theorem safe : 3*a.T i/4 ≤ a.o.T t := by
  by_contra! hbad
  have hp : 3*a.T i/4 ≤ a.T i := by linarith [(h.late.sizes i).1]
  obtain ⟨u,hu,he⟩ := intermediate_value_uIcc
    (show ContinuousOn a.o.T (uIcc (a.z i) t) from fun _ hx =>
      (a.o.dT (active (h.segment hx).arc)).continuousAt.continuousWithinAt)
    (mem_uIcc.mpr (.inr ⟨hbad.le,hp⟩))
  linarith only [(abs_le.mp ((h.segment hu).clock he.ge)).1,he,h.scale,h.pos]

theorem frozen : |a.o.p t-a.o.p (a.z i)| ≤ drift a i ∧ |a.o.h t-a.H i| ≤ drift a i :=
  h.constant h.safe

end Central

end
end Tidal.Belt
