import Tidal.WordEnergy.Bit
import Tidal.Sharp.Tail

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}

open Shadow
variable {a : Train} {C : ℝ} {j : ℕ → ℕ}

def excess (x : ℝ) (a : Train) (j : ℕ → ℕ) (i k : ℕ) :=
  info (word (tail x i) k) - log (a.H (j i+1)/a.H (j (i+k)+1))

theorem entrances (h : Timing.Chain a x j C) (i k : ℕ) :
    h.late.regular.enter (j i+1) k = j (i+k)+1 := by
  rw [h.event,h.event,add_comm i k]
  exact (Function.iterate_add_apply ..).symm

theorem words (h : Timing.Chain a x j C) (hx : Generic.Standard x)
    {B : ℕ → ℝ} (he : ∀ v, |log (a.H (v+1)) - log (a.H v) -
      log (gain (Shadow.phase a.r v))| ≤ B v - B (v+1))
    (hB : ∀ v, 0 ≤ B v) (ht : Tendsto B atTop (𝓝 0)) (i : ℕ) :
    OneBit (excess x a j i) (fun k => B (j (i+k)+1)) (offset (tail x i)) := by
  obtain ⟨y,hy⟩ := hx.exists_pair
  have hp : Paired (Shadow.phase a.r (j i+1)) y := by
    rw [h.at_next]; exact paired_shift hy.joint.joint i
  have hu := bit h.late.regular _ hp (Timing.Chain.energy_pos (a := a)) he hB ht
  have hj : h.late.regular.enter (j i+1) = fun k => j (i+k)+1 := funext (entrances h i)
  unfold difference at hu
  rw [hj,h.at_next] at hu
  exact hu

theorem one_bit (h : Timing.Chain a x j C) (hx : Generic.Standard x) (i : ℕ) :
    OneBit (excess x a j i) (fun k => 18*a.B (3/2) (j (i+k)+1)) (offset (tail x i)) := by
  refine words h hx (B := fun v => 18*a.B (3/2) v) (Sharp.gain_cost h.late)
    (fun v => mul_nonneg (by norm_num) (a.Bpos _ v).le) ?_ i
  simpa only [mul_zero,Function.comp_apply,Train.B,budget] using (tendsto_exp_neg_atTop_nhds_zero.comp
    (a.diverges.const_mul_atTop (by norm_num : (0:ℝ)<3/2))).const_mul (18:ℝ)

end
end Tidal.WordEnergy
