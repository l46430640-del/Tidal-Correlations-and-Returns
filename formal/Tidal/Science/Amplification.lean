import Tidal.Plateau.Guard
import Tidal.Guard.Maximum

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Tides Spectral Optics Precision Guard
open scoped Matrix Classical

variable {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}

namespace Actual
variable (p : Actual g b)
include p

/-- At every time in the observation window and in every choice of axes.
Only the geodesic needs to be fixed before taking late pulses. -/
theorem amplification :
    ∀ᶠ i in atTop, ∀ f : Axes b, ∀ τ ∈ Icc (b.lead i) (b.beat i),
    ∀ e, 0 < e → e ≤ 1/100 → 6 ≤ e^3*‖f.signal g τ‖ →
    ∀ r ∈ Ico (0:ℝ) 1, Amplifies (f.weyl g τ) r e := by
  obtain ⟨_,_,h⟩ := p.moments
  filter_upwards [h] with i hi f τ ht e he he' hs r hr
  apply (hi f τ ht).2.2.high _ he he' hs hr.1 hr.2
  exact p.tide f (b.dated (b.between ht).1)

theorem maximum :
    ∀ᶠ i in atTop, ∀ f : Axes b, ∀ τ ∈ Icc (b.lead i) (b.beat i),
    6000000 ≤ ‖f.signal g τ‖ → ∀ r ∈ Ioo (0:ℝ) 1, ∀ D : Reports,
    ∃ N, D.Worst (f.weyl g τ) N r ∧
      |‖special N-f.signal g τ‖/(gain r*‖f.signal g τ‖)-1| ≤
        100*(6/‖f.signal g τ‖)^(1/3:ℝ) := by
  obtain ⟨_,_,h⟩ := p.moments
  filter_upwards [h] with i hi f τ ht hs r hr D
  exact (hi f τ ht).2.2.maximum (p.tide f (b.dated (b.between ht).1)) D hs hr

end Actual

/-- There is a report of the specified class in the allowed ball on which
the absolute error exceeds B. This is a property of the event, not a
probability distribution on instrument errors. -/
def Vulnerable (D : Reports) (M : Mat) (r B : ℝ) :=
  ∃ N : Mat, N ∈ D.allowed ∧ weight (M-N) ≤ r*Cost.clearance M ∧ invariant N ≠ 0 ∧
    B < ‖special N-special M‖

namespace Risk

def margin (s : ℝ) := (24576000/s)^(1/3:ℝ)
def level (a s : ℝ) := s/(1+a*margin s)

theorem small : Tendsto margin atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (24576000:ℝ))).div_atTop tendsto_id
  have hh := h.rpow_const (p := 1/3) (by norm_num)
  rw [zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] at hh
  exact hh

private theorem scale (D : Reports) {s : ℝ} (hs : 0 < s) (ht : margin s ≤ 1/100) {M : Mat}
    (b : Moments M) (p : Tide M) (hu : 1 ≤ ‖special M‖) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    (level (-30) s < ‖special M‖ → Vulnerable D M r (Guard.gain r*s)) ∧
    (Vulnerable D M r (Guard.gain r*s) → level 100 s < ‖special M‖) := by
  have he : 0 < margin s := by unfold margin; positivity
  have hk : margin s^3 = 24576000/s := by
    rw [margin,← rpow_mul_natCast (by positivity),show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,rpow_one]
  have hg := gain_pos hr.1 hr.2
  have high (ha : s ≤ 4096000*‖special M‖) : Amplifies M r (margin s) := by
    apply b.high p he ht _ hr.1.le hr.2
    rw [hk,div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith only [ha]
  constructor
  · intro hl
    rw [level,div_lt_iff₀ (by linarith)] at hl
    have hi := high (by linarith only [hl,hu,mul_nonneg he.le (norm_nonneg (special M))])
    obtain ⟨N,hN,hD,_,hL⟩ := hi.2
    exact ⟨N,D.tides N hN,hD.le,(hi.1 N hD.le).1,lt_of_lt_of_le (by
      linarith only [mul_lt_mul_of_pos_left hl hg]) hL⟩
  rintro ⟨N,_,hD,_,hL⟩
  have hm := (b.majorant hu hr.1 hr.2 hD).2
  have hi := high (le_of_mul_le_mul_left (by linarith only [hm,hL]) hg)
  rw [level,div_lt_iff₀ (by positivity)]
  exact lt_of_mul_lt_mul_left (by linarith only [hL,(hi.1 N hD).2]) hg.le

def event (g : Weaver.Metric) (f : Axes b) (r : ℕ → ℝ) (D : ℕ → Reports) (s : ℝ) (i : ℕ) :=
  Vulnerable (D i) (f.weyl g (b.beat i)) (r i) (Guard.gain (r i)*s)

def Valid (r : ℕ → ℝ) := ∀ i, r i ∈ Ioo (0:ℝ) 1

/-- The same height thresholds work for all fractions at once. -/
theorem bracket (p : Actual g b) :
    ∀ᶠ s in atTop, ∀ᶠ i in atTop, ∀ (f : Axes b) (r : ℕ → ℝ) (D : ℕ → Reports), Valid r →
      (b.above (level (-30) s) i → event g f r D s i) ∧
      (event g f r D s i → b.above (level 100 s) i) := by
  obtain ⟨_,_,h⟩ := p.moments
  filter_upwards [eventually_gt_atTop 0,small.eventually_le_const (by norm_num : (0:ℝ) < 1/100)] with s hs ht
  filter_upwards [h] with i hi f r D hr
  obtain ⟨hu,_,hm⟩ := hi f (b.beat i) ⟨(b.paired_event i).2.1.le,le_rfl⟩
  have hM : Tide (f.weyl g (b.beat i)) := by
    rw [Logbook.beat,Function.comp_apply,f.at_age _ (b.bit_pos i).le]
    exact p.tide f (b.bit_pos i).le
  have he := scale (D i) hs ht hm hM hu.le (hr i)
  rw [show ‖special (f.weyl g (b.beat i))‖ = _ from (p.magnitudes f i).2] at he
  exact he

end Risk

end
end Tidal.Letter
