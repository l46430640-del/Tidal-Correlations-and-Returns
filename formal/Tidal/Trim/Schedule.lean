import Tidal.Trim.Record
import Tidal.Polarity.Clock
import Tidal.Timing.Counts

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Trim
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real Deviation Watch Crossover
open scoped Classical
variable {x : ℝ} {j k : ℕ} {n : ℝ → ℕ} {F : ℝ → ℝ}

open Timing Shadow
variable {a : Train} {J : ℕ → ℕ} {C K : ℝ} {S : Set ℝ}

def head (w : Stream J) := J 0+1-w.missed

theorem census (w : Stream J) (e : Chain a x J C)
    (he : Tendsto w.era atTop atTop) (hn : Rate w.complete) :
    Census x (head w) w.complete w.total := by
  refine ⟨hn,?_⟩
  filter_upwards [eventually_gt_atTop (w.era 0)] with s hs
  have hl := Polarity.around w he hs
  change J (w.complete s)+1 ≤ index w.passage s ∧
    index w.passage s ≤ J (w.complete s+1)+1 at hl
  rw [e.code_sum,e.code_sum] at hl
  unfold head Stream.total amount
  rw [e.initial]
  have := w.partialPulse
  omega

def removed (x : ℝ) (w : Stream J) (s : ℝ) :=
  longest (digit x) (head w) (w.total s) (w.complete s)

theorem record (w : Stream J) (e : Chain a x J C) (hr : Watch.Regular S) (hx : x ∈ S)
    (hk : 0 ≤ K) (hc : Close K x w.era) (hi : Individual x) :
    Result id w.total (removed x w) :=
  (census w e (w.era_top hr hx hc) (w.counts e hr hx hk hc).1).law hi.stable hi.unbounded

theorem area (w : Stream J) (e : Chain a x J C) (hr : Watch.Regular S) (hx : x ∈ S)
    (hk : 0 ≤ K) (hc : Close K x w.era) (hi : Individual x) :
    Result log (w.total ∘ log) (removed x w ∘ log) :=
  (record w e hr hx hk hc hi).change tendsto_log_atTop tendsto_exp_atTop (.of_forall log_exp)

theorem double (w : Stream J) (e : Chain a x J C) (hr : Watch.Regular S) (hx : x ∈ S)
    (hk : 0 ≤ K) (hc : Close K x w.era) (hi : Individual x) :
    Result sL (w.total ∘ sL) (removed x w ∘ sL) :=
  (record w e hr hx hk hc hi).change Timing.scale_top
    (tendsto_exp_atTop.comp tendsto_exp_atTop) (.of_forall fun s => by simp [sL])

end
end Tidal.Trim
