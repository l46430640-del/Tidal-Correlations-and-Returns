import Tidal.Spelling.Window

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {C : Set ℝ}

def core (C : Set ℝ) := Ioo (1/100000000:ℝ) (1/10000) ∩ gaussMap ⁻¹' C

theorem core_size (hc : MeasurableSet C) :
    (9997/100000000)*phase.real C ≤ phase.real (core C) := by
  have hh := Spelling.window_size (by norm_num : 1 ≤ 10000) 99990000 hc
  norm_num only [Spelling.window,Nat.cast_ofNat,show (10000:ℝ)+99990000 = 100000000 by norm_num] at hh
  unfold core
  linarith only [hh,show 0 ≤ phase.real C from measureReal_nonneg]

end
end Tidal.Cluster
