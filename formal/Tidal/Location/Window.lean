import Tidal.Location.Spot

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! Localize in both clocks with no quadrature: apply the mean
value theorem once to s and once to area time. -/

structure Window (a : Train) (j : ℕ) (t C : ℝ) : Prop extends Controlled a C where
  arc : t ∈ Pulse.arc a j
  close : |a.o.s t| ≤ log (a.T j)^2
  short : |a.o.s t| ≤ a.T (j-1)/4
  small : 2*thin a j ≤ a.v j

namespace Window
variable {a : Train} {j : ℕ} {C t u : ℝ} (w : Window a j t C)
include w

theorem segment (hu : u ∈ uIcc (a.z j) t) : Window a j u C := by
  obtain ⟨ht,hs⟩ := inner w.arc hu
  exact ⟨w.toControlled,ht,hs.trans w.close,hs.trans w.short,w.small⟩

theorem bounds : a.v j ≤ 2*|a.o.p t| ∧ a.o.h t ≤ 2*a.H j := by
  obtain ⟨hp,hh⟩ := freeze w.tail w.arc w.short
  have hb := w.small
  have hv := a.vlt j
  rw [Train.v] at hb hv ⊢
  rw [abs_sub_comm] at hp
  exact ⟨by linarith only [hb,(abs_sub_abs_le_abs_sub ..).trans hp],
    by linarith only [hb,hv,(le_abs_self _).trans hh,abs_nonneg (a.o.p (a.z j))]⟩

theorem displacement : |t-a.z j| * a.v j ≤ 2*|a.o.s t| := by
  obtain ⟨x,hx,he⟩ := mean (t := a.z j) (u := t)
    (fun x hx => (a.o.flow x (active (w.segment hx).arc)).hs)
  have hm := (w.segment hx).bounds.1
  rw [(a.chain j).left,sub_zero] at he
  rw [he,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hm (abs_nonneg (t-a.z j))]

theorem offset : |t-a.z j| * a.v j ≤ 2*log (a.T j)^2 :=
  w.displacement.trans (mul_le_mul_of_nonneg_left w.close two_pos.le)

theorem lag : |t-a.z j| *a.H j ≤ 64*C*log (a.T j)^5 := by
  have hh := ((w.tail.rough _ (a.starts j)).crossing (a.chain j).left).velocity
  rw [Flux.chart_h (a.starts j)] at hh
  change a.H j ≤ 32*C*log (a.T j)^3*a.v j at hh
  have hp := (a.vpos j).trans (a.vlt j)
  have hc : 0 < C := by
    linarith only [w.late.energy j,mul_pos (zero_lt_two.trans_le (w.late.sizes j).1) hp]
  have hl := log_pos (one_lt_two.trans_le (w.late.sizes j).1)
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (t-a.z j)),
    mul_le_mul_of_nonneg_left w.offset (show 0 ≤ C*log (a.T j)^3 by positivity)]

theorem elapsed : |a.o.T t-a.T j| ≤ 2*(|t-a.z j| * a.H j) := by
  obtain ⟨x,hx,he⟩ := mean (t := a.z j) (u := t)
    (fun _ hx => a.o.dT (active (w.segment hx).arc))
  have hx' := active (w.segment hx).arc
  rw [Train.T,he,abs_mul,abs_of_pos (a.o.npos hx')]
  linarith only [mul_le_mul_of_nonneg_left
    ((a.o.n_lt hx').le.trans (w.segment hx).bounds.2) (abs_nonneg (t-a.z j))]

theorem area : |a.o.T t-a.T j| ≤ 128*C*log (a.T j)^5 := by
  linarith only [w.elapsed,w.lag]

/-- At the end of an era the incoming ratio is at most two. -/
theorem retained (h : 1/2 < a.r j) : |a.o.T t-a.T j| ≤ 5*|a.o.s t| := by
  have he : 2*a.H j*a.r j = a.v j*(1+a.r j^2) := (phase_eq (a.vpos j) (a.vlt j)).2.2
  have hl : 2*(1+a.r j^2) ≤ 5*a.r j := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le)
      (sub_nonneg.mpr ((a.observed j).2.le.trans one_le_two))]
  have hv : 4*a.H j ≤ 5*a.v j := by
    apply le_of_mul_le_mul_right _ (a.observed j).1
    linarith only [he,mul_le_mul_of_nonneg_left hl (a.vpos j).le]
  linarith only [w.elapsed,w.displacement,mul_le_mul_of_nonneg_left hv (abs_nonneg (t-a.z j))]

end Window

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ : ℝ}
variable {t θ : ι → ℝ} {l : Filter ι}

theorem locate (hc : ∀ᶠ i in l, Controlled (a i) C) (hp : Tendsto (prev a j) l atTop)
    (ht : ∀ᶠ i in l, t i ∈ arc (a i) (j i)) (hd : 0 < δ)
    (ha : ∀ᶠ i in l, δ ≤ |sin (θ i)|) (he : ∀ᶠ i in l, event (atPoint a t θ i)) :
    ∀ᶠ i in l, Window (a i) (j i) (t i) C := by
  filter_upwards [hc,ht,close_in hc hp ht hd ha he,tiny_drift hc hp,
    hp.eventually (Selection.log_dominated 2 4),hp.eventually (eventually_ge_atTop 1)]
    with i hi ht hs hu hv h1
  have h2 : prev a j i ≤ (a i).T (j i) := (a i).time_mono.monotone (Nat.sub_le _ _)
  exact ⟨hi,ht,hs.trans (pow_le_pow_left₀ (log_nonneg h1)
    (log_le_log (zero_lt_one.trans_le h1) h2) 2),
    hs.trans (show log (prev a j i)^2 ≤ prev a j i/4 by linarith only [hv]),hu⟩

end
end Tidal.Pulse
