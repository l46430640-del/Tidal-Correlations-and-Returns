import Tidal.Tally.Numerals
import Tidal.Tally.Measure

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

theorem subadd (k n : ℕ) :
    log (size (k+n)) ≤ log (size k)+log (size n) := by
  rw [← log_mul (size_pos _).ne' (size_pos _).ne']
  apply log_le_log (size_pos _)
  unfold size
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) n]

theorem directly (e : Chain a x J C) (g : Generic.Standard x) (h : Tail a.o C)
    (hk : 0 < K) (c : ℝ) :
    ∃ D ≥ 0, ∀ᶠ i in atTop, ∀ t ∈ slot a (J i), ∀ y, Duration.Range K (a.o.T t) y →
      |log (c+y)-time x i| ≤ D*log (size i) := by
  obtain ⟨M,hm,hM⟩ := (Polarity.standard g).2.increment
  have hd := overhead_pos (a.T 0) C M c hk
  refine ⟨2*overhead (a.T 0) C K M c+6,by positivity,?_⟩
  have ht := a.diverges.comp ((tendsto_sub_atTop_nat 1).comp e.increasing.tendsto_atTop)
  filter_upwards [ht.eventually (eventually_gt_atTop (4*(1-c)))] with i hi t ht y hy
  have hl : 4*(1-c) ≤ a.o.T t := hi.le.trans (a.o.T_le (a.starts _) ht.1)
  have hf := at_event h ((a.starts _).trans ht.1) hm (hM _ rfl) hk hy c i (energy e ht)
  rwa [dial,max_eq_right (by linarith only [hy.1,hl] : 1 ≤ c+y)] at hf

theorem restarted (e : Chain a x J C) (g : Generic.Standard x) (h : Tail a.o C)
    (hk : 0 < K) (c : ℝ) (k : ℕ) :
    ∃ D ≥ 0, ∀ᶠ n in atTop, ∀ t ∈ slot a (J (k+n)), ∀ y, Duration.Range K (a.o.T t) y →
      |log (c+y)-clock (fun i => Entropy.digit x (k+i)) n| ≤ D*log (size n) := by
  obtain ⟨D,hd,hD⟩ := directly e g h hk c
  let B := D*log (size k)+|time x k|+4*log 2
  have hl := log_two_pos
  have hp : 0 ≤ B := by have := log_size_pos k; unfold B; positivity
  refine ⟨D+B/log 2,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat k).eventually hD] with n hn t ht y hy
  have hh := mul_le_mul_of_nonneg_left (two n) (show 0 ≤ B/log 2 by positivity)
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  have hf := interval e.point k n
  rw [Nat.add_comm n k] at hn
  have ha := hn t ht y hy
  unfold B at *
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,(abs_le.mp ha).1,
    (abs_le.mp ha).2,hh,le_abs_self (time x k),neg_le_abs (time x k),
    mul_le_mul_of_nonneg_left (subadd k n) hd]

end
end Tidal.Tally
