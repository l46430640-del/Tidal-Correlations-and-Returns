import Tidal.Polarity.Gauges

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}
open Turn Tidal.Data Duration Particle
variable {r : ℕ → ℝ} {f : ℝ → ℝ} {K τ : ℝ} {θ : ℝ → ℝ} {vel : ℝ → Velocity}

theorem Gauge.law (g : Gauge a f K) (hc : Chain a x J C) (hp : Tail a.o C)
    (hx : Generic.Standard x) (w : Schedule a J) (d : ℝ) :
    Clocked a w.hit (fun t => log (d + f t)) := by
  obtain ⟨ht,hs⟩ := standard hx
  obtain ⟨M,hm,hb⟩ := hs.increment
  have h := w.observes f g.order.monotoneOn d hp hc hm (hb x (mem_singleton _)) g.positive
    (fun k => g.range _ (w.start k))
  let v := w.observe f g.order.monotoneOn d
  have he := v.era_top hs (mem_singleton _) h
  have hn := (v.counts hc hs (mem_singleton _) (K := 2*overhead (a.T 0) C K M d+6)
    (by have := overhead_pos (a.T 0) C M d g.positive; positivity) h).1
  have hi := tendsto_atTop_add_const_left _ d g.top
  refine ⟨stopAt v,clock_law hc ht hn he,tendsto_log_atTop.comp hi,?_⟩
  filter_upwards [hi.eventually (eventually_gt_atTop 1),eventually_ge_atTop a.o.a] with t ht ht'
  unfold stopAt Timing.index
  congr 1
  ext i
  change log (d+f t) ≤ log (max 1 (d+f (w.hit i))) ↔ t ≤ w.hit i
  rw [log_le_log_iff (zero_lt_one.trans ht) (zero_lt_one.trans_le (le_max_left ..)),
    le_max_iff,or_iff_right ht.not_ge,add_le_add_iff_left,g.order.le_iff_le ht' (w.begin i)]

variable {A D : ℝ → ℝ}

theorem Clocked.congr (h : Clocked a r A) (he : A =ᶠ[atTop] D) : Clocked a r D := by
  obtain ⟨N,hN,ht,hr⟩ := h
  refine ⟨N,hN,ht.congr' he,?_⟩
  filter_upwards [hr,he] with t h1 h2
  rwa [← h2]

theorem area (hc : Chain a x J C) (hp : Tail a.o C) (hx : Generic.Standard x)
    (hr : ∀ i, r i ∈ Pulse.arc a i) :
    Clocked a r (fun t => log (a.o.T t)) := by
  simpa only [zero_add,schedule] using
    (area_gauge hp).law hc hp hx (schedule hc hr) 0

theorem proper (hc : Chain a x J C) (hp : Tail a.o C) (hx : Generic.Standard x)
    (hr : ∀ i, r i ∈ Pulse.arc a i) (hg : Geodesic a.o θ vel)
    (hs : a.o.s 0 = 0) (hτ : 0 < τ) :
    Clocked a r (fun t => log (log (τ/left a.o θ vel t))) := by
  apply ((proper_gauge hp hg hs).law hc hp hx (schedule hc hr) (log τ)).congr
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [log_div hτ.ne' ((finishes hp hg).2 _ ht).1.ne',sub_eq_add_neg]

theorem Clocked.limit {f : ℕ → ℝ} {d : ℝ} (h : Clocked a r A)
    (hf : ∀ N, Law a N → Tendsto (fun s => f (N s)/s) atTop (𝓝 d)) :
    Tendsto (fun t => f (Timing.index r t)/A t) atTop (𝓝 d) := by
  obtain ⟨N,hN,ht,hr⟩ := h
  apply ((hf N hN).comp ht).congr'
  filter_upwards [hr] with t ht
  simp only [Function.comp_apply,ht]

end
end Tidal.Polarity
