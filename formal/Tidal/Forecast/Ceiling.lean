import Tidal.Forecast.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Forecast
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Particle
open Transits Spectral
open scoped Classical
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {x C A B K δ t u ε y m : ℝ}
    {i k : ℕ} {J : ℕ → ℕ}

open BianchiIX Entropy Watch
variable {r M U : ℕ → ℝ} {w : Duration.Schedule a J}

open Crossover

def atTime (a : Train) (U : ℕ → ℝ) (k : ℕ) := a.o.T (U k)

def budget (K : ℝ) (a : Train) (U : ℕ → ℝ) (k : ℕ) :=
  2*atTime a U k-K*log (atTime a U k)

theorem fits (h : ∀ᶠ k in atTop, U k ∈ strip a ψ (J k)) (K : ℝ) :
    Cap K a J ψ (budget K a U) :=
  h.mono fun _ hi => ⟨_,hi,(sub_add_cancel _ _).le⟩

theorem large (e : Timing.Chain a x J C) (h : ∀ᶠ k in atTop, U k ∈ strip a ψ (J k)) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)/2 ≤ atTime a U k := by
  filter_upwards [h,eventually_ge_atTop 2] with k hk hh
  have hl := e.increasing (by omega : k-1<k)
  have hu := a.o.T_le (a.starts (J k-1)) (arc_slot (holds hk)).1
  have ht := (e.uniform_late (k-1)).trans
    ((a.time_mono.monotone (Nat.le_sub_one_of_lt hl)).trans hu)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at ht
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hh
  unfold atTime
  linarith only [hp,ht]

theorem sharp (e : Timing.Chain a x J C) (h : ∀ᶠ k in atTop, U k ∈ strip a ψ (J k))
    (K : ℝ) :
    Watch.Precision (budget K a U) ∧
    Tendsto (fun k => budget K a U k/atTime a U k) atTop (𝓝 2) := by
  have ht : Tendsto (atTime a U) atTop atTop := date e h
  have hm : ∀ᶠ k in atTop, atTime a U k ≤ budget K a U k := by
    filter_upwards [ht.eventually (Selection.log_dominated 1 K)] with i hi
    rw [pow_one] at hi
    unfold budget
    linarith only [hi]
  refine ⟨⟨tendsto_atTop_mono' _ hm ht,?_⟩,?_⟩
  · have hu := log_size_zero.mul_const 2
    rw [zero_mul] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hm,ht.eventually (eventually_gt_atTop 0)] with i hi hp
      exact div_nonneg (log_size_pos i).le (hp.le.trans hi)
    filter_upwards [hm,large e h,eventually_gt_atTop (0:ℕ)] with i hi hh hp
    have hy : 0 < (i:ℝ) := by positivity
    rw [show log (size i)/(i:ℝ)*2 = log (size i)/(i/2:ℝ) by field_simp]
    exact div_le_div_of_nonneg_left (log_size_pos i).le (by positivity) (hh.trans hi)
  have hx := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul K).const_sub 2
  rw [mul_zero,sub_zero] at hx
  apply hx.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,id_eq,budget,sub_div,mul_div_cancel_right₀ _ hi.ne',mul_div_assoc]

end
end Tidal.Forecast
