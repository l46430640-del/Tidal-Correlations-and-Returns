import Tidal.Instant.Estimate

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical

/-! The fine time scale at a crossing is T/log(T)^2. Bounds
with powers of log T leave enough room for a forward interval
of this length in units of the expansion. -/

variable {ι : Type} {l : Filter ι} {f : ι → ℝ}

open Flux

theorem dominates (k : ℕ) (c : ℝ) :
    ∀ᶠ T in atTop, c*log T^k ≤ Xi T := by
  filter_upwards [Selection.log_dominated (k+2) c,eventually_gt_atTop 1] with T h ht
  rw [Xi,le_div_iff₀ (pow_pos (log_pos ht) _),mul_assoc,← pow_add]
  exact h

theorem xi_top : Tendsto Xi atTop atTop := by
  apply tendsto_atTop.2
  intro b
  simpa only [pow_zero,mul_one] using dominates 0 b

theorem cheaper : ∀ᶠ T in atTop, 2*Xi T ≤ T := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with T ht hl
  rw [Xi,← mul_div_assoc,div_le_iff₀ (pow_pos (log_pos ht) _),mul_comm (2:ℝ) T]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans ht.le)

def fine {u : Ultrafilter ι} (ht : Tendsto f u atTop) : Scale ι :=
  ⟨u,Xi ∘ f,xi_top.comp ht⟩

theorem fine_epoch {u : Ultrafilter ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
    (hc : ∀ᶠ i in u, Controlled (a i) C) (ht : Tendsto (current a j) u atTop) :
    Epoch (fine ht) a j C := by
  have hp := xi_top.comp ht
  refine ⟨hc,?_,reader ?_⟩
  · filter_upwards [ht.eventually cheaper,hp.eventually (eventually_ge_atTop 0)] with i hi h
    change 0 ≤ Xi (current a j i) at h
    change Xi (current a j i) ≤ current a j i
    linarith
  intro b hb
  rw [Germ.abs_def]
  apply Germ.coe_le.mpr
  filter_upwards [ht.eventually (eventually_gt_atTop 1),ht.eventually (dominates 1 (1/b))]
    with i hi he
  change |current a j i| ≤ exp (b*Xi (current a j i))
  have hh := zero_lt_one.trans hi
  rw [abs_of_pos hh,← log_le_log_iff hh (exp_pos _),log_exp]
  rwa [pow_one,one_div,inv_mul_le_iff₀ hb] at he

theorem tanh_gap (X : ℝ) :
    1-tanh (X/2) ≤ 2*exp (-X) := by
  have he : exp (-X) = exp (-(X/2))/exp (X/2) := by
    rw [← exp_sub]; congr 1; ring
  rw [tanh_eq,he]
  have hp := exp_pos (X/2)
  have hn := exp_pos (-(X/2))
  field_simp
  nlinarith

theorem small_at_zero {x : State} (hz : x 1 = 0) {C : ℝ} (he : Tidal.Data.Ratios C x)
    (hh : State.h x ≤ 1) :
    State.φ x ≤ 4*exp (-Xi (x 0)) := by
  obtain ⟨hu,hg,_⟩ := gap_sq hz
  have hp := gap_strict hz
  have h0 := (abs_nonneg _).trans hp.le
  have hl : Flux.gap x ≤ 1 := by
    nlinarith only [hu,sq_nonneg (speed x),hh,State.hpos x]
  have ht := he.side
  rw [show x 0/(2*log (x 0)^2) = Xi (x 0)/2 by unfold Xi; ring] at ht
  have hm : Flux.gap x - |State.h x-2*State.n x| ≤ 2*exp (-Xi (x 0)) := by
    have h1 := mul_le_mul_of_nonneg_right (tanh_gap (Xi (x 0))) h0
    linarith only [ht,h1,mul_le_of_le_one_right
      (show 0 ≤ 2*exp (-Xi (x 0)) by positivity) hl]
  have hb := mul_le_mul hm (show Flux.gap x+|State.h x-2*State.n x| ≤ 2 by linarith)
    (by positivity) (by positivity)
  nlinarith only [hb,hg,sq_abs (State.h x-2*State.n x)]

theorem twist_near {a : Train} {j : ℕ} {t C : ℝ} (w : Window a j t C) :
    logTwist a.o t ≤ log 4 - Xi (a.T j) + 256*C*log (a.T j)^5 := by
  have hs := a.starts j
  have hz := (a.chain j).left
  have hh := (w.tail.rough _ hs).crossing hz
  have h₀ : State.h (State.chart a.o (a.z j)) ≤ 1 := by
    rw [Flux.chart_h hs]; exact w.tail.energy _ hs
  have hp := small_at_zero hz hh h₀
  have hf : State.φ (State.chart a.o (a.z j)) = a.o.φ (a.z j) := exp_log (a.o.φpos hs)
  rw [hf] at hp
  change a.o.φ (a.z j) ≤ 4*exp (-Xi (a.T j)) at hp
  have he := log_le_log (a.o.φpos hs) hp
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  obtain ⟨u,hu,hd⟩ := mean (t := a.z j) (u := t)
    (fun _ h => dlogTwist (active (w.segment h).arc))
  have ht := active (w.segment hu).arc
  have h1 : |4*a.o.n u-2*a.o.h u| ≤ 4*a.H j := by
    rw [abs_le]
    constructor <;> linarith only [a.o.npos ht,a.o.n_lt ht,(w.segment hu).bounds.2]
  have h2 := congrArg abs hd
  simp only [abs_mul] at h2
  have hl : logTwist a.o (a.z j) ≤ log 4 + -Xi (a.T j) := he
  linarith only [h2,hl,w.lag,le_abs_self (logTwist a.o t-logTwist a.o (a.z j)),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-a.z j))]

end
end Tidal.Instant
