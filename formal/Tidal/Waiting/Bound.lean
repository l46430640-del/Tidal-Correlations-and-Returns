import Tidal.Spelling.Branches

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Waiting
noncomputable section
open scoped NNReal

open BianchiIX Real Entropy Deviation
open scoped ENNReal
variable {x : ℝ} {k n a m : ℕ}

def mass (w : GaussWords k) := phase.real (gaussCylinder w.val)

def misses (w : GaussWords k) (a m : ℕ) :=
  {x : ℝ | Point x ∧ ∀ i < m, word (gaussMap^[a+i*k] x) k ≠ w}

theorem excluded (w : GaussWords k) (a m n : ℕ) (hn : n < m) :
    phase.real (Cluster.cloud (misses w a m) (a+(n+1)*k)) ≤
    phase.real (Cluster.cloud (misses w a m) (a+n*k)) * (1-mass w/2) := by
  let E := misses w a m
  let b := a+n*k
  let S := gaussMap^[b] ⁻¹' gaussCylinder w.val
  have hp : a+(n+1)*k = b+k := by rw [Nat.succ_mul,← Nat.add_assoc]
  have hm : Cluster.cloud E (b+k) ≤ᵐ[phase] Cluster.cloud E b \ S := by
    filter_upwards [point_ae] with x hx he
    refine ⟨Cluster.cloud_mono (Nat.le_add_right ..) he,?_⟩
    intro hf
    obtain ⟨y,hy,hxy⟩ := (Cluster.prefix_mem hx).mp he
    exact hy.2 n hn ((same_word.mp (hxy.shift le_rfl)).trans ((hx.iter b).eq_word hf))
  have he := measureReal_sdiff_add_inter (μ := phase) (s := Cluster.cloud E b)
    (show MeasurableSet S from (measurable_gaussMap.iterate _) (measurableSet_gaussCylinder _))
    (measure_ne_top _ _)
  have hl : 1/2*phase.real (Cluster.cloud E b)*mass w ≤
      phase.real (Cluster.cloud E b ∩ S) :=
    (Spelling.cloud E b (measurableSet_gaussCylinder _)).1
  rw [hp]
  have hu : phase.real (Cluster.cloud E (b+k)) ≤ phase.real (Cluster.cloud E b \ S) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hm)
  exact hu.trans (by
    change _ ≤ phase.real (Cluster.cloud E b)*_
    linarith only [he,hl])

theorem bound (w : GaussWords k) (a m : ℕ) :
    phase.real (misses w a m) ≤ exp (-(mass w/2)*m) := by
  have hh (n : ℕ) (hn : n ≤ m) :
      phase.real (Cluster.cloud (misses w a m) (a+n*k)) ≤ exp (-(mass w/2)*n) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,exp_zero]
      exact (measureReal_mono (subset_univ _)).trans (by simp [measureReal_def,phase])
    | succ n ih =>
      refine (excluded w a m n hn).trans ?_
      rw [Nat.cast_succ,mul_add,mul_one,exp_add]
      exact (mul_le_mul_of_nonneg_left (show 1-mass w/2 ≤ exp (-(mass w/2)) by
        linarith only [add_one_le_exp (-(mass w/2))]) measureReal_nonneg).trans
        (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hn)) (exp_pos _).le)
  exact (measureReal_mono (Cluster.covers (fun _ h => h.1) (a+m*k))).trans (hh m le_rfl)

end
end Tidal.Waiting
