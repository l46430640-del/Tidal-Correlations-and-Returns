import Tidal.Tally.Measure
import Tidal.Summits.Clocks

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

variable (p : Cutoff.Track a γ C δ) (e : Chain a x J C) (r : Record a J γ w)
include p e r

variable (g : Generic.Standard x)
include g

theorem area : Law x γ w log (fun L t => a.o.T t < L) := by
  have h := Polarity.area_gauge p.tail
  apply measured p e r g h.order.monotoneOn h.positive 0 h.range tendsto_log_atTop
    tendsto_exp_atTop (.of_forall log_exp)
  filter_upwards [eventually_gt_atTop 1] with L hL t _
  rw [dial,zero_add,log_lt_log_iff (zero_lt_one.trans_le (le_max_left ..)) (zero_lt_one.trans hL),
    max_lt_iff,and_iff_right hL]

theorem curvature (τ : ℝ) :
    Law x γ w sL (fun L t => t < Cutoff.cutoff a.o γ τ L) := by
  apply measured p e r g p.rises (Cutoff.coefficient_pos C) (log τ) (fun _ ht => p.span ht) Timing.scale_top
    (tendsto_exp_atTop.comp tendsto_exp_atTop) (.of_forall fun s => by simp [sL])
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with L hL t ht
  exact (p.prior_iff ht hL).symm

theorem time {R : ℝ → ℝ} (hτ : 0 < τ)
    (h : Polarity.Gauge a (fun t => -log (R t)) K) (hr : ∀ t ≥ a.o.a, 0 < R t) :
    Law x γ w sL (fun L t => τ/L < R t) := by
  apply measured p e r g h.order.monotoneOn h.positive (log τ) h.range Timing.scale_top
    (tendsto_exp_atTop.comp tendsto_exp_atTop) (.of_forall fun s => by simp [sL])
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
    with L hl hL t ht
  rw [reading_lt hL,← log_lt_log_iff (div_pos hτ hl) (hr t ht),log_div hτ.ne' hl.ne']
  constructor <;> intro he <;> linarith

theorem flight (hv : Geodesic a.o γ v) (hτ : 0 < τ) :
    Law x γ w sL (fun L t => τ/L < left a.o γ v t) := by
  have hh := (a.chain 0).left
  rw [p.launch,hv.zero] at hh
  exact time p e r g hτ (Polarity.proper_gauge p.tail hv hh)
    (fun t ht => ((finishes p.tail hv).2 _ (hv.zero.ge.trans ht)).1)

theorem normal (hz : a.o.a = 0) (θ : ℝ) (hτ : 0 < τ) :
    Law x γ w sL (fun L t => τ/L < left a.o (fun _ => θ) (fun _ => Rest.still) t) := by
  let F := Particle.proper a.o (fun _ => θ) (fun _ => Rest.still)
  have hf : ∀ t ≥ a.o.a, HasDerivAt F (lapse a.o t θ) t := by
    intro t ht
    have hd := (Rest.normal_clock hz θ).deriv t (hz.ge.trans ht)
    simpa only [Particle.rate,Rest.still,div_one,F] using! hd
  exact time p e r g hτ (Summits.normal_gauge p.tail hf)
    (fun t ht => (lower_pos ht).trans_le (Summits.normal_bounds p.tail hf ht).1)

end
end Tidal.Tally
