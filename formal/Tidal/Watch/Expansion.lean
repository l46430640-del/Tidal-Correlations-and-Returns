import Tidal.Watch.Blocks
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology Real
namespace Tidal.Watch.Horizon
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {T Z : ℕ → ℝ}

/-- Only the expansion rate on the tested scale matters. -/
structure Rate (Z T : ℕ → ℝ) : Prop where
  point : ∀ i, Point (Z i)
  top : Tendsto T atTop atTop
  cost : ∀ k : ℕ → ℕ, ∀ v > 0, Tendsto (fun i => k i/T i) atTop (𝓝 v) →
    Tendsto (fun i => sum (Z i) (k i)/T i) atTop (𝓝 (h*v))

theorem regular {x : ℕ → ℝ} {a : ℕ → ℕ} {S : Set ℝ}
    (hr : Regular S) (hx : ∀ i, x i ∈ S) (ht : Tendsto T atTop atTop)
    (ha : Tendsto (fun i => log (size (a i))/T i) atTop (𝓝 0)) :
    Rate (fun i => gaussMap^[a i] (x i)) T := by
  refine ⟨fun i => (hr.point _ (hx i)).iter _,ht,?_⟩
  intro n b hb hn
  have hj : Tendsto n atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hn.pos_mul_atTop hb ht).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hh := ha.div hn hb.ne'
  rw [zero_div] at hh
  have hu : Tendsto (fun i => log (size (a i))/n i) atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  refine ((hr.asymptotic (.of_forall hx) hj hu).mul hn).congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_div_cancel₀ (by positivity : (n i:ℝ) ≠ 0)

theorem speed : 2*log 3 < h := by
  rw [h,lt_div_iff₀ (by have := log_pos one_lt_two; positivity)]
  have hp := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2
  have hu := mul_le_mul log_three_lt_d9.le log_two_lt_d9.le (log_pos one_lt_two).le (by norm_num)
  linarith only [hp,hu]

variable {a b c : ℝ}

theorem trial (ht : Tendsto T atTop atTop) (ha : 0 < a) :
    Tendsto (fun i => (⌊a*T i⌋₊:ℝ)/T i) atTop (𝓝 a) := by
  have hh := (tendsto_nat_floor_div_atTop.comp (ht.const_mul_atTop ha)).mul_const a
  rw [one_mul] at hh
  exact hh.congr fun i => by
    simp only [Function.comp_apply,mul_comm a (T i),← div_div,div_mul_cancel₀ _ ha.ne']

theorem separate (H : Rate Z T) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ i in atTop, ⌊a*T i⌋₊ < ⌊b*T i⌋₊ ∧
      2*log 3*((⌊b*T i⌋₊:ℝ)-⌊a*T i⌋₊) < sum (Z i) ⌊b*T i⌋₊ - sum (Z i) ⌊a*T i⌋₊ := by
  have hb := ha.trans hab
  have ht := trial H.top ha
  have hu := trial H.top hb
  have hc := ((hu.sub ht).const_mul (2*log 3)).eventually_lt
    ((H.cost _ _ hb hu).sub (H.cost _ _ ha ht))
    (by rw [← mul_sub]; exact mul_lt_mul_of_pos_right speed (sub_pos.mpr hab))
  filter_upwards [ht.eventually_lt hu hab,hc,H.top.eventually (eventually_gt_atTop 0)] with i hi hh hp
  rw [div_lt_div_iff_of_pos_right hp] at hi
  rw [← sub_div,← sub_div,← mul_div_assoc,div_lt_div_iff_of_pos_right hp] at hh
  exact ⟨by exact_mod_cast hi,hh⟩

theorem longer (H : Rate Z T) (hb : 0 < b) (hc : h*b < c) :
    ∀ᶠ i in atTop, 16*exp (-(c*T i)) < exp (-sum (Z i) (⌊b*T i⌋₊+2)) := by
  have ht := (trial H.top hb).add (H.top.const_div_atTop 2)
  rw [add_zero] at ht
  have hu : Tendsto (fun i => ((⌊b*T i⌋₊+2:ℕ):ℝ)/T i) atTop (𝓝 b) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_div] using ht
  have hc' := (H.cost _ _ hb hu).add (H.top.const_div_atTop (log 16))
  rw [add_zero] at hc'
  filter_upwards [hc'.eventually_lt_const hc,H.top.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [← add_div,div_lt_iff₀ hp] at hi
  rw [← exp_log (by norm_num : (0:ℝ) < 16),← exp_add,exp_lt_exp]
  linarith only [hi]

end
end Tidal.Watch.Horizon
