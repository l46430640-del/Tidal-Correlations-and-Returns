import Tidal.Spelling.Peak
import Tidal.Scale.Lag

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical
open Subsequence (letter)

def ongoing (x y : ℝ) (n : ℕ) :=
  tally (fun i => letter x (n+i)) (gap x y-n)

/-- Count the common ones beyond the first three letters starting
at the length split. The initial three allow for stopping distortion. -/
def shared (x y : ℝ) := ongoing x y (Echo.splitAt x y+3)

def target (u : ℕ → Bool) (k : ℕ) :=
  if tally u (stop u k) = k then spell u (stop u k) else ∅

theorem length (u : ℕ → Bool) (k : ℕ) : phase (target u k) ≤ ENNReal.ofReal (peak k) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  unfold target
  split
  next h => exact below h
  simp [(peak_pos k).le]

theorem reaches {x y : ℝ} {k n : ℕ} (h : k ≤ ongoing x y n) :
    gaussMap^[n] y ∈ target (fun i => letter x (n+i)) k := by
  let u (i) := letter x (n+i)
  have ht : k ≤ tally u (gap x y-(n)) := h
  obtain ⟨hl,hk,_⟩ := stopped ht
  change _ ∈ target u k
  rw [target,if_pos hk]
  intro i hi
  rw [← Subsequence.letter_tail]
  by_contra hd
  have he : gap x y ≤ n+i := Nat.sInf_le (show n+i ∈ {j | differs x y j} from Ne.symm hd)
  omega

theorem occurs {x y : ℝ} {k : ℕ} (h : k ≤ shared x y) :
    let n := Echo.splitAt x y
    gaussMap^[n+3] y ∈ target (fun i => letter x (n+3+i)) k :=
  reaches h

theorem tail {A σ l r : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (h : Scale.Calibrated A σ S f) (ha : Scale.error A ≤ 1/32)
    (hm : MeasurableSet S) (hf : Measurable f) (hl : l ∈ S) (hr : 0 < r) (k : ℕ) :
    volume (Ioo 0 r ∩ {ε | l+ε ∈ S ∧ k ≤ shared (f l) (f (l+ε))}) ≤
      ENNReal.ofReal (19/2*peak k*r) := by
  let u (n i : ℕ) := letter (f l) (n+3+i)
  have hv (n) : MeasurableSet (target (u n) k) := by
    unfold target
    split
    · exact Fresh.measurable_spell ..
    exact MeasurableSet.empty
  refine (measure_mono ?_).trans (h.test ha hm hf hl hr hv (peak_pos k).le
    (fun n => length (u n) k))
  exact fun _ he => ⟨he.1,he.2.1,occurs he.2.2⟩

end
end Tidal.Spelling
