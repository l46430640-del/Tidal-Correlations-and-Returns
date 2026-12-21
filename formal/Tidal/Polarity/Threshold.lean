import Tidal.Polarity.Band

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

def perEra (a : Train) (J : ℕ → ℕ) (b c : Bool) (u : ℝ) :=
  Tendsto (fun n => count b c (q a.r) u (J n+1)/n) atTop (𝓝 (log u/(2*log 2)))

theorem exact_high (h : Chain a x J C) (i : ℕ) : 1 < q a.r i :=
  (one_lt_div (h.late.regular.exactPhase i).1).mpr (h.late.regular.exactPhase i).2

theorem initial (h : Chain a x J C) (b c : Bool) : perEra a J b c 1 := by
  simp [perEra,count,mark,fun i => not_lt.mpr (exact_high h i).le]

theorem extend (h : Chain a x J C) (hx : Typical x) (hk : 1 ≤ k)
    (hp : perEra a J b c k) (ht : t ∈ Ioc (0:ℝ) 1) : perEra a J b c (k+t) := by
  have hh := (by_era h hx b c hk ht).add hp
  simpa only [band,sub_div,sub_add_cancel,perEra] using! hh

theorem whole (h : Chain a x J C) (hx : Typical x) (b c : Bool)
    (hk : 1 ≤ k) : perEra a J b c k := by
  induction k,hk using Nat.le_induction with
  | base => simpa using initial h b c
  | succ k hk ih =>
    rw [Nat.cast_succ]
    exact extend h hx hk ih ⟨one_pos,le_rfl⟩

theorem threshold (h : Chain a x J C) (hx : Typical x) (b c : Bool)
    (hu : 1 ≤ u) : perEra a J b c u := by
  let k := ⌊u⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hu)
  have hv : (k:ℝ) ≤ u := Nat.floor_le (zero_le_one.trans hu)
  have hp := whole h hx b c hk
  rcases hv.eq_or_lt with he|he
  · rwa [← he]
  have hq : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  simpa only [show (k:ℝ)+(u-k) = u by ring] using extend h hx hk hp
    (show u-k ∈ Ioc (0:ℝ) 1 from ⟨sub_pos.mpr he,by linarith⟩)

end
end Tidal.Polarity
