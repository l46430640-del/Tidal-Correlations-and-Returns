import Tidal.Tube.Fidelity

open Set Filter Topology Real
namespace Tidal.Tube
noncomputable section
open BianchiIX MeasureTheory Deviation Calibration
open Pencil (hit era)
open Mixing (I J γ)
open scoped Classical ENNReal

/-! Strong law for the literal number of accepted pairs. The unit of
normalization is a sum of stationary probabilities, not an empirical fit. -/

open Letter

def count {A C A' C' x y : ℝ} (b : Logbook A C x) (c : Logbook A' C' y)
    (w : ℕ → ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => |residuals b c i| ≤ w i).card

def expected (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, probability (w i)

variable {w : ℕ → ℝ} {A C A' C' x y : ℝ}

structure Reliable (w : ℕ → ℝ) (q : Pair) : Prop where
  edges : clear w q
  typical : Tendsto (expected w) atTop atTop →
    Tendsto (fun n => Mixing.hits (window ∘ w) n q / expected w n) atTop (𝓝 1)

theorem reliable (hw : ∀ i, w i ∈ I) : ∀ᵐ q ∂area, Reliable w q := by
  by_cases h : Tendsto (expected w) atTop atTop
  · have hg : Mixing.Good (window ∘ w) := fun i => connected (hw i).2
    filter_upwards [clear_ae w,Mixing.strong hg h] with q hq ht using ⟨hq,fun _ => ht⟩
  filter_upwards [clear_ae w] with q hq using ⟨hq,fun ht => (h ht).elim⟩

variable (r : Reliable w (x,y)) (hw : ∀ i, w i ∈ I) (b : Logbook A C x) (c : Logbook A' C' y)
include r hw

theorem Reliable.discrepancy :
    ∃ d : ℝ, ∀ᶠ n in atTop, (count b c w n:ℝ) = Mixing.hits (window ∘ w) n (x,y) + d := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (agreement hw r.edges b c)
  refine ⟨(count b c w m:ℝ) - Mixing.hits (window ∘ w) m (x,y),eventually_atTop.mpr ⟨m,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => ring
  | succ n hn ih =>
    have h : (if |residuals b c n| ≤ w n then (1:ℝ) else 0) =
        Mixing.mark (window ∘ w) n (x,y) := by
      simp [hm n hn,Mixing.mark,Mixing.event,Set.indicator]
    simp only [count,← Finset.sum_boole,Mixing.hits,Finset.sum_range_succ] at ih ⊢
    rw [ih,h]
    ring

theorem Reliable.rate (h : Tendsto (expected w) atTop atTop) :
    Tendsto (fun n => (count b c w n:ℝ) / expected w n) atTop (𝓝 1) := by
  obtain ⟨d,hd⟩ := r.discrepancy hw b c
  have ht := (r.typical h).add (h.const_div_atTop d)
  rw [add_zero] at ht
  exact ht.congr' (hd.mono fun n hn => by simp only [hn,add_div])

end
end Tidal.Tube
