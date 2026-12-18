import Tidal.Solo.Block
import Tidal.Scale.Borders

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {x z : ℝ} {n k d : ℕ}

theorem pulse (x : ℝ) (n k : ℕ) (hz : z ∈ Ioo (0:ℝ) 1) :
    Echo.Pulse (n+(common k).length) 0
      (branch x n (gaussWord (variant k 3) z))
      (branch x n (gaussWord (variant k 4) z)) := by
  obtain ⟨ha,hb,hc⟩ := Echo.corner (Echo.three hz).1 (Echo.three hz).2
    (d := 3) (r := 0) (by simp) (by simp)
  have hh : bit (Echo.add 3 (Echo.add 3 z)) = bit (Echo.add 4 (Echo.add 3 z)) :=
    not_ne_iff.mp fun he => by have := (hc.2.2 0).mp he; omega
  let w := (word x n).val ++ common k
  have hw : Echo.Legal w := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (word x n).property.2 _ hi
    exact legal _ _ hi
  have ht := (Echo.extend hw ha hb hc hh).2.2.2
  unfold w at ht
  rw [List.length_append,zero_add,(word x n).property.1,gaussWord_append,gaussWord_append] at ht
  rw [variant,variant,gaussWord_append,gaussWord_append]
  exact ht

theorem starts (hd : 1 ≤ d) (hz : z ∈ Ioo (0:ℝ) 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, gaussWord (variant k d) z = gaussWord [3,1,3] t := by
  let w := List.replicate (2*k+15) 3 ++ [d,3]
  have hw : Echo.Legal w := by
    simp [Echo.Legal,w,List.mem_replicate]; grind
  refine ⟨_,gaussWord_mem_open_unit w hw hz,?_⟩
  rw [← gaussWord_append]
  have hm : variant k d = [3,1,3] ++ w := by
    rw [variant,common,show 2*k+16 = (2*k+15)+1 from rfl,List.replicate_succ]
    simp [w]
  rw [hm]

theorem bounds (hd : 1 ≤ d) (hz : z ∈ Ioo (0:ℝ) 1) :
    gaussWord (variant k d) z ∈ Ioo (1/4+1/100:ℝ) (1/2) := by
  obtain ⟨t,ht,he⟩ := starts (k := k) hd hz
  rw [he]
  refine ⟨farther ht,?_⟩
  have hu := (gaussWord_mem_open_unit [1,3] (by simp) ht).1
  change gaussInv (3:ℕ) (gaussWord [1,3] t) < _
  rw [gaussInv,Nat.cast_ofNat]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

end
end Tidal.Solo
