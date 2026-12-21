import Tidal.Polarity.Intervals
import Tidal.Pulse.Arc
import Tidal.Generic.Recurrent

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

theorem standard (h : Generic.Standard x) : Typical x ∧ Watch.Regular {x} :=
  let ⟨_,hp⟩ := h.exists_pair
  ⟨resolved hp.continuous,hp.left.moving⟩

/-- One arbitrary sample per sweep suffices. The choice of a point can
depend on the whole trajectory. -/
def schedule (hc : Chain a x J C) (hr : ∀ i, r i ∈ Pulse.arc a i) : Schedule a J where
  bit k := r (J k)
  hit := r
  initial := 0
  partialHit := Nat.zero_le _
  begin i := Pulse.active (hr i)
  interlace _ := ⟨le_rfl,Pulse.arc_order (Nat.lt_succ_self _) (hr _) (hr _)⟩
  ordered := monotone_nat_of_le_succ fun _ => Pulse.arc_order (Nat.lt_succ_self _) (hr _) (hr _)
  sorted := monotone_nat_of_le_succ fun _ =>
    Pulse.arc_order (hc.increasing (Nat.lt_succ_self _)) (hr _) (hr _)
  localize _ := Pulse.arc_slot (hr _)

/-- On a train with a regular initial phase any increasing gauge in
this range yields the same law after taking its logarithm. -/
structure Gauge (a : Train) (f : ℝ → ℝ) (K : ℝ) : Prop where
  positive : 0 < K
  order : StrictMonoOn f (Ici a.o.a)
  range : ∀ t ≥ a.o.a, Duration.Range K (a.o.T t) (f t)

theorem area_gauge (h : Tail a.o C) : Gauge a a.o.T 1 := by
  refine ⟨one_pos,a.o.T_strict,fun t ht => ?_⟩
  have hp := (h.large _ ht).1
  rw [Duration.Range,one_mul]
  exact ⟨by linarith,le_mul_of_one_le_right (by linarith) (one_le_pow₀ (log_ge_one h ht))⟩

theorem proper_gauge (h : Tail a.o C) (hg : Geodesic a.o θ vel) (hs : a.o.s 0 = 0) :
    Gauge a (fun t => -log (left a.o θ vel t)) (Duration.B C (vel 0).G) := by
  have hp := (hg.unit 0 le_rfl).1
  refine ⟨by unfold Duration.B; linarith [abs_nonneg C],?_,fun t ht => ?_⟩
  · rw [hg.zero]
    exact fun _ ht _ hu htu => neg_lt_neg (log_lt_log ((finishes h hg).2 _ hu).1
      (order hg ht hu htu))
  obtain ⟨hl,hu⟩ := clock_range h hg hs (hg.zero.ge.trans ht) le_rfl
  exact ⟨by linarith only [hl,(h.large _ ht).1],hu⟩

theorem Gauge.top (h : Gauge a f K) : Tendsto f atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (a.o.T_atTop.atTop_div_const (by norm_num : (0:ℝ)<4))
  filter_upwards [eventually_ge_atTop a.o.a] with t ht using (h.range _ ht).1

def Clocked (a : Train) (r : ℕ → ℝ) (A : ℝ → ℝ) :=
  ∃ N : ℝ → ℕ, Law a N ∧ Tendsto A atTop atTop ∧
    ∀ᶠ t in atTop, N (A t) = Timing.index r t

end
end Tidal.Polarity
