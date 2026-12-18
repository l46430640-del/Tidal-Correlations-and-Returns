import Tidal.Cluster.Room
import Tidal.Grid.Radix

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- The ratio of the square growth to the displayed grid grows as
log log H. The price for this separation is still nonsummable on
dyadic batches, even at the critical exponent. -/
def batch (s H : ℕ) := H^(4*s+6)
def endAt (s H : ℕ) := (4*s+6)*batch s H
def target (s H : ℕ) := (batch s H:ℝ)*log H^(s+1)*log (log H)
def top (s H : ℕ) := 2*log ((batch s H:ℝ)*log H^(s+1))+log (log (log H))
def grid (R s H : ℕ) := 2*(R:ℝ)^Grid.places R (top s H)

variable {R s H : ℕ}

theorem log_top : Tendsto (fun H : ℕ => log H) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem iter_top : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
  tendsto_log_atTop.comp log_top

theorem logs {H : ℕ} (hl : 1 ≤ log (log H)) (hH : 1 ≤ H) : 1 ≤ log H := by
  have hu : 0 ≤ log H := log_nonneg (by exact_mod_cast hH)
  by_contra! hh
  linarith only [hl,log_nonpos hu hh.le]

theorem batch_top (s : ℕ) : Tendsto (batch s) atTop atTop :=
  tendsto_pow_atTop (by omega : 4*s+6 ≠ 0)

theorem batch_ge (s H : ℕ) : H ≤ batch s H :=
  Nat.le_self_pow (by omega) _

theorem lower (hR : 1 < R) (s H : ℕ) : 1 ≤ grid R s H := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR.le
  unfold grid
  exact one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hr)

theorem upper {R H : ℕ} (hR : 1 < R) (s : ℕ) (hH : 1 ≤ H) (hl : 1 ≤ log (log H)) :
    grid R s H ≤ 2*R*((batch s H:ℝ)*log H^(s+1))^2*log (log H) := by
  have hb : 1 ≤ (batch s H:ℝ) := by exact_mod_cast hH.trans (batch_ge s H)
  have hp := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (n := s+1) (logs hl hH))
  have h := Grid.bounded hR (show 0 ≤ top s H from
    add_nonneg (mul_nonneg two_pos.le (log_nonneg hp)) (log_nonneg hl))
  refine (mul_le_mul_of_nonneg_left h two_pos.le).trans_eq ?_
  rw [top,exp_add,two_mul (log _),exp_add,exp_log (zero_lt_one.trans_le hp),
    exp_log (zero_lt_one.trans_le hl)]
  ring

theorem fine {d : ℝ} (hR : 1 < R) (s : ℕ) (hH : 1 ≤ H) (hl : 1 ≤ log (log H))
    (h : 2*R ≤ d*log (log H)) : grid R s H ≤ d*target s H^2 := by
  refine (upper hR s hH hl).trans ?_
  rw [target,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg
    (sq_nonneg ((batch s H:ℝ)*log H^(s+1))) (zero_le_one.trans hl))]

theorem target_bounds (s : ℕ) (hH : 1 ≤ H) (hl : 1 ≤ log (log H)) :
    (batch s H:ℝ) ≤ target s H ∧ target s H ≤ (batch s H:ℝ)^2 := by
  have h₀ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hv := logs hl hH
  have hm : log H ≤ H := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le h₀)]
  have hn : log (log H) ≤ (H:ℝ) := by
    linarith only [hm,log_le_sub_one_of_pos (zero_lt_one.trans_le hv)]
  rw [target,mul_assoc,sq]
  refine ⟨le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hv) hl),?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [batch,Nat.cast_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hv) hm _) hn
    (zero_le_one.trans hl) (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ h₀ (by omega)

theorem room (hR : 1 < R) (s : ℕ) :
    ∀ᶠ H in atTop, Room (grid R s H) (target s H) H (s+1) := by
  filter_upwards [eventually_ge_atTop 160000000800000001,iter_top.eventually (eventually_ge_atTop 1),
    iter_top.eventually (eventually_ge_atTop (400000*(R:ℝ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (200000:ℝ))]
    with H hH hl hq hh
  have hv : 1 ≤ H := by omega
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast hv
  have he := (target_bounds s hv hl).1
  have ht : 0 < target s H :=
    (show (0:ℝ) < batch s H by exact_mod_cast hv.trans (batch_ge s H)).trans_le he
  have hu : (H:ℝ)+1 ≤ H^2 := by nlinarith
  refine ⟨hH,zero_lt_one.trans_le (lower hR s H),ht,?_,?_,?_⟩
  · rw [div_eq_inv_mul]
    exact fine hR s hv hl (by linarith only [hq])
  · refine le_trans ?_ he
    rw [cap,← pow_mul,batch,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 200000)]
  refine le_trans ?_ he
  rw [cap,← pow_succ',batch,Nat.cast_pow]
  refine (mul_le_mul hh (pow_le_pow_left₀ (by positivity) hu _)
    (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ hp (by omega)

end
end Tidal.Cluster
