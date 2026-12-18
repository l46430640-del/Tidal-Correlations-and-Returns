import Tidal.Cutoff.First

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

open Timing Duration

def measure (o : Orbit) (θ : ℝ → ℝ) (t : ℝ) := log (K o θ t)

structure Track (a : Train) (θ : ℝ → ℝ) (C δ : ℝ) : Prop extends Controlled a C where
  launch : a.z 0 = a.o.a
  stable : StableOn a δ
  full : Pulse.complete a θ δ

variable {a : Train} {θ : ℝ → ℝ} {C δ t x M τ L : ℝ} {j : ℕ → ℕ}

def peak (o : Orbit) (θ : ℝ → ℝ) := through (measure o θ) o.a
def cutoff (o : Orbit) (θ : ℝ → ℝ) (τ L : ℝ) := stop (measure o θ) o.a (log L-log τ)

namespace Track
variable (p : Track a θ C δ)
include p

theorem point {i : ℕ} (ht : t ∈ arc a i) : Stable a i t (θ t) :=
  p.stable _ _ _ ht ((p.full _).speed t ht).1

theorem sample (ht : a.o.a ≤ t) :
    0 < K a.o θ t ∧ ContinuousAt (K a.o θ) t ∧
      Range (coefficient C) (a.o.T t) (measure a.o θ t) := by
  obtain ⟨i,hi⟩ := cover (p.launch.le.trans ht)
  obtain ⟨_,v,_,hv⟩ := (p.full i).speed t hi
  exact ⟨(log_scale ht (p.point hi).pos).1,Cutoff.continuous ht hv,(p.point hi).range p.tail hi⟩

theorem cont : ContinuousOn (measure a.o θ) (Ici a.o.a) :=
  fun _ ht => ((p.sample ht).2.1.log (p.sample ht).1.ne').continuousWithinAt

theorem high : Tendsto (measure a.o θ) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop a.o.a).mono fun _ ht => (p.sample ht).2.2.1)
    (a.o.T_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4))

theorem stop_spec (hτ : 0 < τ) (hl : 0 < L) :
    let u := cutoff a.o θ τ L
    a.o.a ≤ u ∧ L ≤ τ*K a.o θ u ∧
    (τ*K a.o θ a.o.a ≤ L → τ*K a.o θ u = L) ∧
    ∀ t, a.o.a ≤ t → t < u → τ*K a.o θ t < L := by
  have h := Cutoff.first p.cont p.high (log L-log τ)
  have hu : a.o.a ≤ cutoff a.o θ τ L := h.1.1
  have he (t) (ht : a.o.a ≤ t) : log (τ*K a.o θ t) = log τ+measure a.o θ t :=
    log_mul hτ.ne' (p.sample ht).1.ne'
  refine ⟨hu,?_,?_,?_⟩
  · rw [← log_le_log_iff hl (mul_pos hτ (p.sample hu).1),he _ hu]
    exact sub_le_iff_le_add'.mp h.1.2
  · intro hh
    have ha := log_le_log (mul_pos hτ (p.sample le_rfl).1) hh
    rw [he _ le_rfl] at ha
    have hh' := equality p.cont p.high (show measure a.o θ a.o.a ≤ log L-log τ by linarith)
    apply log_injOn_pos (mul_pos hτ (p.sample hu).1) hl
    rw [he _ hu,cutoff,hh']
    ring
  intro t ht he'
  rw [← log_lt_log_iff (mul_pos hτ (p.sample ht).1) hl,he _ ht]
  have hb := (Cutoff.before p.cont p.high ht).mpr he'
  linarith only [(attains p.cont ht (right_mem_Icc.mpr ht)).trans_lt hb]

theorem rises : MonotoneOn (peak a.o θ) (Ici a.o.a) := monotone p.cont

theorem span (ht : a.o.a ≤ t) :
    Range (coefficient C) (a.o.T t) (peak a.o θ t) := by
  obtain ⟨u,hu,he,_⟩ := maximum p.cont ht
  refine ⟨(p.sample ht).2.2.1.trans (attains p.cont ht (right_mem_Icc.mpr ht)),?_⟩
  unfold peak
  rw [he]
  apply (p.sample hu.1).2.2.2.trans
  have hh := a.o.T_le hu.1 hu.2
  have hp := coefficient_pos C
  have h0 : 0 < a.o.T u := by linarith [(p.tail.large u hu.1).1]
  have h1 := Duration.log_ge_one p.tail hu.1
  gcongr
  exact mul_nonneg hp.le (h0.le.trans hh)

def stream (w : Schedule a j) (τ : ℝ) := w.observe _ p.rises (log τ)

theorem close (w : Schedule a j) (τ : ℝ)
    (hc : Chain a x j C) (hm : 0 ≤ M) (hx : Watch.Calm M x) :
    Close (2*overhead (a.T 0) C (coefficient C) M (log τ)+6) x (p.stream w τ).era :=
  w.observes _ _ _ p.tail hc hm hx (coefficient_pos C) (fun k => p.span (w.start k))

theorem prior_iff (ht : a.o.a ≤ t) (hL : 1 < log L) :
    dial (log τ) (peak a.o θ t) < sL L ↔ t < cutoff a.o θ τ L := by
  rw [reading_lt hL,← lt_sub_iff_add_lt',peak,cutoff,Cutoff.before p.cont p.high ht]

end Track

end
end Tidal.Cutoff
