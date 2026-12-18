import Tidal.Near.Data

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

variable {ι : Type} {l : Filter ι} {u : Ultrafilter ι} {s : Scale ι}
  {a : ι → Train} {j : ι → ℕ} {C : ℝ} {t θ c : ι → ℝ} {d : ι → Chart} {m : ι → Profile}
  {B : ℝ} {y r : ι → ℝ}

/-- A scale at which the full coordinate domain grows, and all
errors, including those off the central worldline, are negligible. -/
structure Matches {ι : Type} (s : Scale ι) (d : ι → Chart) (m : ι → Profile) : Prop where
  active : ∀ᶠ i in s.u, (d i).o.a ≤ (d i).t
  domain : ∀ B, ∀ᶠ i in s.u, band B ⊆ (d i).domain
  center : Read s (fun i => error (d i) (m i)) 0

namespace Matches
variable (w : Matches s d m)
include w

theorem state_bound (hb : 0 ≤ B) (hy : ∀ᶠ i in s.u, y i ∈ band B)
    (hr : ∀ᶠ i in s.u, r i ∈ band B) :
    Read s (fun i => ‖(d i).chart (y i) (r i)-model (m i) (y i) (r i)‖) 0 := by
  obtain ⟨D,_,hD⟩ := stability law hb (envelope B)
  have he := w.center.mul (Read.const s D)
  rw [zero_mul] at he
  refine squeezed he ?_
  filter_upwards [w.active,w.domain B,he.lt (Read.one _) zero_lt_one,hy,hr]
    with i ht hi hh hy hr
  rw [abs_of_nonneg (norm_nonneg _)]
  rw [← error_eq _ _ ht] at hh ⊢
  exact hD hi ((d i).solution ht) (homogeneous (m i)) (bounded (m i) hb) hh _ hy _ hr

theorem components (hb : 0 ≤ B) (hy : ∀ᶠ i in s.u, y i ∈ band B)
    (hr : ∀ᶠ i in s.u, r i ∈ band B) (k : Fin 8) :
    Read s (fun i => coords ((d i).field (y i) (r i)) k - coords ((m i).state (y i)) k) 0 := by
  refine squeezed (w.state_bound hb hy hr) (.of_forall fun i => ?_)
  rw [Prod.norm_def,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (coords ((d i).field (y i) (r i))-coords ((m i).state (y i))) k).trans (le_max_left ..)

theorem smooth (hb : 0 ≤ B) (p : List Dir) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in s.u, Near (d i) (m i) B ε p := by
  apply (w.domain B).and
  exact eventually_all.mpr fun j => eventually_all.mpr fun k => by
    obtain ⟨D,_,hD⟩ := estimate hb j k p
    have he := w.center.mul (Read.const s D)
    rw [zero_mul] at he
    filter_upwards [w.active,w.domain B,
      he.lt (Read.const s (min 1 ε)) (Read.nn (lt_min one_pos hε))]
      with i hi ha hh u hu r hr
    exact (hD _ _ hi ha (lt_min_iff.mp hh).1 u hu r hr).trans_lt (lt_min_iff.mp hh).2

end Matches

theorem window_accuracy (ht : Tendsto (current a j) l atTop)
    (hw : ∀ᶠ i in l, Window (a i) (j i) (t i) C) (θ c : ι → ℝ) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, error (chartAt (a i) (c i) (t i) (θ i))
      (approx (a i) (j i) (t i) (θ i)) ≤ exp (-(b*Flux.Xi (current a j i))) := by
  obtain ⟨b,hb,he⟩ := uniform (Instant.xi_top.comp ht)
    (fun u hu => window_data (ht.mono_left hu) (hw.filter_mono hu) θ c)
  exact ⟨b,hb,he.mono fun i hi => (le_abs_self _).trans hi⟩

structure Inner (a : Train) (j : ℕ) (t C : ℝ) : Prop extends Wide a j C where
  arc : t ∈ Pulse.arc a j
  close : |coordinate a j t| ≤ width a j

theorem Inner.window {a : Train} {j : ℕ} {t C : ℝ} (h : Inner a j t C) : Window a j t C :=
  h.toWide.window h.arc (h.close.trans (by linarith only [h.pos]))

theorem match_window (hp : Tendsto (prev a j) u atTop)
    (hw : ∀ᶠ i in u, Inner (a i) (j i) (t i) C) (θ c : ι → ℝ) :
    Matches (slow hp) (fun i => chartAt (a i) (c i) (t i) (θ i))
      (fun i => approx (a i) (j i) (t i) (θ i)) := by
  have ht := forward hp
  refine ⟨hw.mono fun _ hi => active hi.arc,?_,?_⟩
  · intro B
    filter_upwards [hw,((width_top hp).atTop_div_const (by norm_num : (0:ℝ)<4)).eventually
      (eventually_gt_atTop B)] with i hi hh v hv
    have hw' := hi.room hi.arc hi.close
    change (a i).o.a < t i+v/(a i).o.h (t i)
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ ((a i).o.hpos (active hi.arc))]
    linarith only [(abs_le.mp (show |v| ≤ B from hv)).1,hh,hw']
  obtain ⟨b,hb,he⟩ := window_accuracy ht (hw.mono fun _ hi => hi.window) θ c
  refine small_iff.mpr ⟨b,hb,?_⟩
  filter_upwards [he,hp.eventually (eventually_ge_atTop 1),
    ht.eventually (Instant.dominates 2 1)] with i hi h1 h2
  rw [one_mul] at h2
  have hl : log (prev a j i)^2 ≤ Flux.Xi (current a j i) :=
    (pow_le_pow_left₀ (log_nonneg h1) (log_le_log (zero_lt_one.trans_le h1)
      ((a i).time_mono.monotone (Nat.sub_le _ _))) _).trans h2
  rw [abs_of_nonneg (show 0 ≤ error _ _ from norm_nonneg _)]
  exact hi.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hl hb.le)))

theorem smooth_window (hp : Tendsto (prev a j) l atTop)
    (hw : ∀ᶠ i in l, Inner (a i) (j i) (t i) C) (θ c : ι → ℝ)
    (hb : 0 ≤ B) (p : List Dir) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, Near (chartAt (a i) (c i) (t i) (θ i))
      (approx (a i) (j i) (t i) (θ i)) B ε p :=
  ultra fun _ hu => (match_window (hp.mono_left hu) (hw.filter_mono hu) θ c).smooth hb p ε hε

end
end Tidal.Zoom
