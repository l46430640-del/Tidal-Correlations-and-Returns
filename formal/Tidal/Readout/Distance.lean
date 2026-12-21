import Tidal.Readout.Fingerprint

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Readout
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Letter Optics Cost BianchiIX Entropy Watch Crossover
open scoped Classical
variable {K B T Y Z z c m l A C x : ℝ} {i : ℕ} {W N : Mat}
  {b : Logbook A C x} {g : Weaver.Metric} {a : ℂ} {M L τ U : ℕ → ℝ} {P : ℕ → Mat}

/-- Positivity of the quoted margin rules out even a zero report. -/
theorem distance_pos (hl : 0 ≤ l) (hy : 0 < 2*Cost.area N-l) :
    0 < clearance N ∧ clearance N = exp (2*Cost.area N) := by
  have hp : 0 < clearance N := by
    apply (clearance_nonneg _).lt_of_ne
    intro hh
    rw [Cost.area,← hh,log_zero] at hy
    linarith only [hl,hy]
  exact ⟨hp,by rw [Cost.area,mul_div_cancel₀ _ two_ne_zero,exp_log hp]⟩

theorem comparison (hl : 0 ≤ l) (hy : log 2 ≤ 2*Cost.area N-l)
    (he : weight (W-N) ≤ exp l) :
    clearance W/2 ≤ clearance N ∧ clearance N ≤ 2*clearance W := by
  have hp := distance_pos hl ((log_pos one_lt_two).trans_le hy)
  have hb : 2*exp l ≤ clearance N := by
    rw [hp.2,← exp_log two_pos,← exp_add,exp_le_exp,exp_log two_pos]
    linarith only [hy]
  have hc := abs_le.mp ((lipschitz W N).trans he)
  constructor <;> linarith only [hc.1,hc.2,hb,hp.1]

theorem relative (hl : 0 ≤ l) (hk : 0 ≤ K) (hy : K + log 2 ≤ 2*Cost.area N-l)
    (he : weight (W-N) ≤ exp l) :
    weight (W-N) ≤ exp (-K)*clearance W := by
  have h := le_trans (le_add_of_nonneg_left hk) hy
  have hd := comparison hl h he
  refine he.trans (le_trans (b := exp (-K)*(clearance N/2)) ?_
    (mul_le_mul_of_nonneg_left (by linarith only [hd.2]) (exp_pos _).le))
  rw [(distance_pos hl ((log_pos one_lt_two).trans_le h)).2,mul_div_assoc',
    le_div_iff₀ two_pos,← exp_add,← exp_log two_pos,← exp_add,exp_le_exp,exp_log two_pos]
  linarith only [hy]

theorem span (hf : 2 ≤ T) (ht : 1 ≤ log T)
    (hb : exp T ≤ clearance W) (hu : clearance W ≤ 2*exp (K*T*log T^3)^2)
    (he : clearance W/2 ≤ clearance N ∧ clearance N ≤ 2*clearance W) :
    Duration.Range (K+1) T (Cost.area N) := by
  have h := (div_le_div_of_nonneg_right hb two_pos.le).trans he.1
  have hl := log_le_log (by positivity) h
  have hr := log_le_log ((by positivity : 0 < exp T/2).trans_le h)
    (he.2.trans (mul_le_mul_of_nonneg_left hu two_pos.le))
  rw [log_div (by positivity) two_ne_zero,log_exp] at hl
  rw [log_mul two_ne_zero (by positivity),log_mul two_ne_zero (by positivity),log_pow,log_exp] at hr
  push_cast at hr
  have h₃ := log_le_sub_one_of_pos two_pos
  have h₄ := le_mul_of_one_le_right (two_pos.le.trans hf) (one_le_pow₀ ht (n := 3))
  unfold Cost.area
  exact ⟨by linarith only [hl,hf,h₃],by linarith only [hr,h₃,hf,h₄]⟩

end
end Tidal.Readout
