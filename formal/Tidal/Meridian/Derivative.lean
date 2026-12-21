import Tidal.Meridian.Angle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}

def cost : ℕ → ℝ
  | 0 => 1
  | k+1 => 1+2^k*((1+cost k)*cost k)

theorem cost_pos (k : ℕ) : 0 < cost k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [cost]; positivity

theorem regular (s ν θ x : ℝ) :
    ContDiffAt ℝ ∞ (h s ν θ) x ∧ ContDiffAt ℝ ∞ (z s ν θ) x := by
  have hc := (cone_pos s (θ+ν*x)).ne'
  unfold h z
  constructor <;> simp only [tilt,spin,cone] <;> fun_prop (disch := exact hc)

theorem bend_bound {B : ℝ} (hh : Control w k x (h s ν θ) B) :
    Control w k x (b s ν θ) (1+B) := by
  obtain ⟨hl,hr⟩ := units s
  have ht := hh.scale (exp (-|s|)*sinh s)
  apply (((Control.const _).mono hl).sub (ht.mono
    (mul_le_of_le_one_left hh.nonneg hr))).cong
  exact Eventually.of_forall (fun y => bend ..)

theorem direction (s κ θ x : ℝ) (k : ℕ) :
    Control (step κ s) k x (h s (exp κ) θ) (cost k) ∧
    Control (step κ s) k x (z s (exp κ) θ) (cost k) := by
  obtain ⟨hh,hz⟩ := regular s (exp κ) θ x
  induction k with
  | zero => exact ⟨Control.low hh (tilt_le ..) _,Control.low hz (spin_le ..) _⟩
  | succ k ih =>
    have hc := cost_pos k
    have hb := bend_bound ih.1
    have hu : 1 ≤ cost (k+1) := by rw [cost]; exact le_add_of_nonneg_right (by positivity)
    refine ⟨Control.up hh ((tilt_le ..).trans hu) ?_,Control.up hz ((spin_le ..).trans hu) ?_⟩
    · rw [dh',cost]
      exact (hb.mul ih.2).mono (le_add_of_nonneg_left zero_le_one)
    · rw [dz',cost]
      have he := (hb.mul ih.1).scale (-1)
      rw [abs_neg,abs_one,one_mul] at he
      exact he.mono (le_add_of_nonneg_left zero_le_one)

end
end Tidal.Meridian
