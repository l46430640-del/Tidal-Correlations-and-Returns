import Tidal.Readout.Distance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

variable {H : ℝ}

theorem guard (hh : log 10 ≤ H) (hm : 0 ≤ m)
    (hw : Guard.Protects W) (hs : 1 < ‖special W‖)
    (he : weight (W-N) ≤ exp (-(m+4*H))*clearance W) :
    1/2 ≤ ‖special N‖ ∧
    ‖special N-special W‖ ≤ exp (-(m+3*H))*‖special W‖ := by
  have hp := (log_pos (by norm_num : (1:ℝ) < 10)).trans_le hh
  have hu : exp (-(m+3*H)) ≤ 1/100 := by
    rw [show (1:ℝ)/100 = exp (-(log 10+log 10)) by
      rw [exp_neg,exp_add,exp_log (by norm_num : (0:ℝ)<10)];norm_num,exp_le_exp]
    linarith only [hh,hm,hp]
  have ht := (hw _ (exp_pos _).le hu N (show Guard.Accept W N _ by
    rw [Guard.Accept,mul_assoc]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (clearance_nonneg _))
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<10),← exp_log (by norm_num : (0:ℝ)<10),
      ← exp_add,exp_le_exp]
    linarith only [hh])).2
  have ha := norm_sub_norm_le (special W) (special N)
  rw [norm_sub_rev] at ha
  exact ⟨by linarith only [hs,ha,ht,mul_le_mul_of_nonneg_right hu (norm_nonneg (special W))],ht⟩

theorem accuracy (hh : log 10 ≤ H) (hm : 0 ≤ m) (ht : m+2*H ≤ 2*T)
    (hw : Guard.Protects W) (hs : 1 < ‖special W‖) (hu : ‖special W‖ ≤ exp H)
    (he : weight (W-N) ≤ exp (-(m+4*H))*clearance W)
    (hr : 1/2 ≤ ‖special N‖ →
      |Tilt.phase N-z| ≤ exp H*(exp (-2*T) + ‖special N-special W‖)) :
    |Tilt.phase N-z| ≤ exp (-m) := by
  obtain ⟨hn,hc⟩ := guard hh hm hw hs he
  have hb : H + log 2 ≤ 2*H := by
    linarith only [hh,log_le_log two_pos (by norm_num : (2:ℝ)≤10)]
  apply (hr hn).trans
  rw [mul_add]
  have h₁ : exp H * exp (-2*T) ≤ exp (-m)/2 := by
    rw [← exp_add,le_div_iff₀ two_pos,← exp_log two_pos,← exp_add,exp_le_exp]
    rw [exp_log two_pos]
    linarith only [ht,hb]
  have h₂ : exp H * ‖special N-special W‖ ≤ exp (-m)/2 := by
    refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hu
      (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [le_div_iff₀ two_pos,← exp_add,← exp_add,← exp_log two_pos,← exp_add,exp_le_exp]
    linarith only [hb]
  linarith only [h₁,h₂]

end
end Tidal.Readout
