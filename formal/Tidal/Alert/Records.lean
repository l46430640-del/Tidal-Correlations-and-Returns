import Tidal.Alert.Joint
import Tidal.Echo.Experiments

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)
open Letter Letter.Sensor

variable {α : Type} {f : Bool × ℕ → α} {K U m b x y B η A C d : ℝ} {L n : ℕ}

theorem Predict.enlarge (h₁ : 0 < b) (h₂ : 0 < K) (hh : K ≤ U)
    (hs : 1 ≤ log m) (ht : 0 < m-U*log m)
    (hu : (slot b U m:ℝ) < log (m-U*log m)/b+2)
    (z : Predict f A C d B η b K x y m L n) : Predict f A C d B η b U x y m L n := by
  intro g e s he hv p q hp hq
  obtain ⟨a,ha,hj,hw⟩ := z g e s he hv p q hp hq
  have hl := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hs)
  have hm : 0 < m+K*log m :=
    by linarith only [ht,hl,mul_pos h₂ (zero_lt_one.trans_le hs)]
  have hL := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (log_le_log ht (sub_le_sub_left hl m)) h₁.le) ha.lower
  have hU := Nat.ceil_mono (div_le_div_of_nonneg_right
    (log_le_log hm (add_le_add_right hl m)) h₁.le)
  refine ⟨a,⟨ha.first,ha.before,hL,ha.upper.trans hU,?_,ha.correct,ha.contrast.trans hh⟩,
    hj.trans hh,hw⟩
  have hi : (slot b U m:ℝ) < ((a+2:ℕ):ℝ) := by push_cast; linarith only [hu,hL]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hi)

variable {δ σ l c : ℝ} {u : Flux.Base} {D E : Set ℝ}

/-- One rule for both observables at ordinary steps. At each successful
round the two centers give the exact index and the change on a log scale.
The same two successive test rounds suffice for both observables. -/
theorem both (p : Letter.Family δ d C σ l c u D)
    (B : ℝ) (hη : 0 < η) (hb : 0 < b) (hh : b < h) :
    ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ ε in 𝓝[D] 0,
      let x := Selection.record u l
      let y := phases u l D ε
      let read := fun {α : Type} (f : Bool × ℕ → α) =>
        Predict f (u 0) C (Data.margin d) B η b K x y (Crossover.m ε) L
      read Prod.fst (Crossover.gap x y) ∧ read Prod.snd (Echo.splitAt x y) := by
  obtain ⟨⟨_,c₁⟩,_,c₂⟩ := joint p
  obtain ⟨K,hK,V,hV⟩ := c₁.measure (u 0) C B p.setup.arcs.buffer hη hb hh
  obtain ⟨U,hU,W,hW⟩ := c₂.measure (u 0) C B p.setup.arcs.buffer hη hb hh
  have hu := hK.trans_le (le_max_left K U)
  refine ⟨_,hu,max V W,fun L hL => ?_⟩
  filter_upwards [hV L ((le_max_left ..).trans hL),hW L ((le_max_right ..).trans hL),
    c₁.late.eventually (slot_bounds hb hu)] with ε hv hw hm
  exact ⟨hv.enlarge hb hK (le_max_left ..) hm.1 hm.2.1 hm.2.2.2,
    hw.enlarge hb hU (le_max_right ..) hm.1 hm.2.1 hm.2.2.2⟩

/-- Even the exceptional comparisons with no differing bit have a
detectable first unequal spacing, without prior knowledge of the step. -/
theorem every {Z : ℝ → ℝ} (z : Echo.Uniform E Z) (A C B : ℝ)
    (hd : 0 < d) (hη : 0 < η) (hb : 0 < b) (hh : b < h) :
    ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ q in Echo.fine E,
      Predict Prod.snd A C d B η b K (Z q.1) (Z q.2) (Echo.scale q) L (Echo.index Z q) :=
  (lengths z).measure _ _ _ hd hη hb hh

theorem site {z : ℝ} {e : Logbook A C z} {g : Weaver.Metric} {w : Particle.Velocity}
    (hc : Echo.Station g e x w d) : Site (Data.margin d) g e :=
  ⟨hc.clearance,hc.toActual⟩

theorem consecutive {γ : Type} {k : Bool × ℕ → γ} {a a' n' : ℕ} {p q r s : ℕ → ℝ}
    (h₁ : Report f x m b K L n a p q) (h₂ : Report k x m b K L n' a' r s) :
    a ≤ a'+1 ∧ a' ≤ a+1 := ⟨h₁.upper.trans h₂.narrow,h₂.upper.trans h₁.narrow⟩

theorem heard {g : Weaver.Metric} {e : Logbook A C x} {s : Logbook A C y} {p q : ℕ → ℝ}
    (h : Predict f A C d B η b K x y m L n) (he : Site d g e) (hs : Site d g s)
    (hp : Series η B b g e L p) (hq : Series η B b g s L q)
    {u : Axes e} {v : Axes s} (hu : Readings g u) (hv : Readings g v)
    (c w : ℕ → Scan.Cut) :
    ∃ a j, Report f x m b K L n a p q ∧ Found f (p a) (q a) (exp (-power b a)) j ∧
      0 < j ∧ a+j = n ∧ |2*log (e.continuants a).1-log |p a-q a|-m| ≤ K ∧
      First (fun i => decoded f (u.signal g) c i ≠ decoded f (v.signal g) w i) (a+j) := by
  obtain ⟨a,ha,hc,ht⟩ := h _ _ _ he hs _ _ hp hq
  obtain ⟨j,hj⟩ := ha.first.1.2
  have hh := ha.correct j hj
  have hn := ha.before
  exact ⟨a,j,ha,hj,by omega,hh,hc,ht _ hj _ _ hu hv c w⟩

end
end Tidal.Alert
