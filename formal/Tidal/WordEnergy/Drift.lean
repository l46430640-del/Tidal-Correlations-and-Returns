import Tidal.WordEnergy.Density
import Tidal.Phase.Energy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}

open Shadow
variable {H r B : ℕ → ℝ} (R : Regular r)

def drift (R : Regular r) (H : ℕ → ℝ) (i k : ℕ) :=
  base H r (R.enter i k) - base H r i + Entropy.sum (Shadow.phase r i) k

def difference (R : Regular r) (H : ℕ → ℝ) (i k : ℕ) :=
  info (word (Shadow.phase r i) k) - log (H i/H (R.enter i k))

include R in
theorem valid (i : ℕ) : Point (Shadow.phase r i) := ⟨R.exactPhase i,R.irrational i⟩

theorem separate (hH : ∀ j, 0 < H j) (i k : ℕ) :
    difference R H i k = (offset (Shadow.phase r i) + drift R H i k) +
      residual (Shadow.phase r i) k := by
  have hx := valid R i
  unfold difference drift base Shadow.scale
  rw [log_div (hH i).ne' (hH _).ne',R.gauss_at,split hx,hx.exact]
  unfold scale tail
  ring

variable (he : ∀ j, |log (H (j+1)) - log (H j) - log (gain (Shadow.phase r j))| ≤ B j - B (j+1))

include he in
theorem increment (i k : ℕ) :
    |drift R H i (k+1) - drift R H i k| ≤ B (R.enter i k) - B (R.enter i (k+1)) := by
  rw [drift,drift,Entropy.sum,Entropy.sum,birkhoffSum_succ,cost,R.enter_succ,← R.gauss_at]
  convert R.era_clock he (R.enter i k) using 2
  ring

include he in
theorem later (i : ℕ) (hm : k ≤ m) :
    |drift R H i m - drift R H i k| ≤ B (R.enter i k) - B (R.enter i m) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    exact (abs_sub_le _ (drift R H i m) _).trans
      ((add_le_add (increment R he i m) ih).trans (by linarith))

include he in
theorem convergence (hB : ∀ j, 0 ≤ B j) (ht : Tendsto B atTop (𝓝 0)) (i : ℕ) :
    ∃ e : ℝ, Tendsto (drift R H i) atTop (𝓝 e) ∧ |e| ≤ B i ∧
      ∀ k, |e - drift R H i k| ≤ B (R.enter i k) := by
  have hb (k m : ℕ) (hk : k ≤ m) : |drift R H i m - drift R H i k| ≤ B (R.enter i k) :=
    (later R he i hk).trans (sub_le_self _ (hB _))
  have hc : CauchySeq (drift R H i) :=
    cauchySeq_of_le_tendsto_0' (B ∘ R.enter i) (fun k m hk => by
      rw [dist_comm,Real.dist_eq]; exact hb k m hk) (ht.comp (R.enter_strict i).tendsto_atTop)
  obtain ⟨e,he'⟩ := cauchySeq_tendsto_of_complete hc
  have hr (k : ℕ) : |e - drift R H i k| ≤ B (R.enter i k) :=
    le_of_tendsto (he'.sub_const _).abs ((eventually_ge_atTop k).mono fun m => hb k m)
  refine ⟨e,he',?_,hr⟩
  have hz : drift R H i 0 = 0 := by simp [drift,Regular.enter,Entropy.sum]
  simpa only [hz,sub_zero,show R.enter i 0 = i from rfl] using hr 0

end
end Tidal.WordEnergy
