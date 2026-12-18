import Tidal.Advance.Reserve

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical
open Particle Tides Instant Spectral Watch

namespace Snapshot

open scoped Matrix.Norms.Frobenius

theorem accepts (n : ℕ) {K : ℝ} (hk : 0 < K) (k : ℝ) :
    ∃ L > 0, ∀ᶠ T in atTop, ∀ (M N : Mat) (Z : ℝ), Cost.Resolves M T Z (K*log T) →
      Optics.weight (M-N) ≤ exp (k*log T^(n+1)) →
      |Cost.area N - T| ≤ L*log T ∧ Guard.Accept M N (exp (-nats n N)) := by
  let L := K+|2*log (1-1/2)|
  have hl : 0 < L := by unfold L; positivity
  let J := k+2*K+log 10
  refine ⟨L,hl,?_⟩
  filter_upwards [reserve n hl J,Selection.log_dominated (n+1) J,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with T h h₁ h₂ h₃ M N Z hh hn
  have hs := pow_le_pow_right₀ h₂ (show 1 ≤ n+1 by omega)
  rw [pow_one] at hs
  have he := mul_le_mul_of_nonneg_left hs hk.le
  have hf := mul_le_mul_of_nonneg_left (one_le_pow₀ h₂ (n := n+1))
    (log_pos (show (1:ℝ)<10 by norm_num)).le
  have ha := hh.clock
  rw [Cost.area,abs_le] at ha
  have bound {u : ℝ} (hu : u + J*log T^(n+1) ≤ 2*T) :
      Optics.weight (M-N) ≤ exp (-u)/10*Cost.clearance M := by
    refine hn.trans ?_
    rw [div_mul_eq_mul_div,← exp_log hh.valid,← exp_add,
      ← exp_log (show (0:ℝ)<10 by norm_num),← exp_sub]
    apply exp_le_exp.mpr
    unfold J at hu
    linarith only [hu,he,hf,ha.1]
  have hm := bound (u := 0) (by linarith)
  rw [neg_zero,exp_zero,Precision.frobenius,norm_sub_rev,← Precision.frobenius] at hm
  have hq := hh.noise (show (1/2:ℝ) ∈ Ico 0 1 by norm_num)
    (hm.trans (mul_le_mul_of_nonneg_right (by norm_num) hh.valid.le))
  have hx : |Cost.area N-T| ≤ L*log T := by
    refine hq.clock.trans ?_
    unfold L
    linarith only [mul_le_mul_of_nonneg_left h₂ (abs_nonneg (2*log (1-1/2))),
      neg_le_abs (2*log (1-1/2))]
  refine ⟨hx,?_⟩
  rw [Guard.Accept,mul_assoc]
  exact bound (h _ hx).1

end Snapshot

end
end Tidal.Letter
