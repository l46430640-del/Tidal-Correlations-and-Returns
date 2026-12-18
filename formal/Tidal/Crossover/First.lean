import Tidal.Crossover.Curve

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Locate the first different event from the denominator recurrence on
the unchanged side. Positions start at zero, so this index is exactly
the number of equal initial bits. -/

def differs (x y : ℝ) (n : ℕ) := bit (gaussMap^[n] x) ≠ bit (gaussMap^[n] y)
def gap (x y : ℝ) := sInf {n | differs x y n}
def alarm (x ε : ℝ) := sInf {n | 1 ≤ ε*Q x n^2}

variable {x y ε B : ℝ} {k : ℕ} {Y : ℝ → ℝ} {D : Set ℝ}

theorem first_eq {P : ℕ → Prop} (hp : First P k) : sInf {n | P n} = k :=
  le_antisymm (Nat.sInf_le (show k ∈ {n | P n} from hp.1))
    (le_of_not_gt fun h => hp.2 _ h (Nat.sInf_mem ⟨k,hp.1⟩))

theorem Scale.predict (hs : Scale x ε k) :
    alarm x ε ∈ Icc k (k+2*span (5/log 2) k) ∧
      First (fun n => 1 ≤ ε*Q x n^2) (alarm x ε) := by
  obtain ⟨i,hi,he⟩ := hs.forecast
  unfold alarm
  rw [first_eq he]
  exact ⟨hi,he⟩

theorem first_gap (ha : Bits x y k) {n : ℕ} (hn : 0 < n)
    (ht : |diagSum error (shifted x y k) n| ≤ tol 3*n) :
    gap x y ∈ Icc k (k+n) ∧ First (differs x y) (gap x y) := by
  have he : ∃ i ≤ k+n, differs x y i := by
    by_contra! h
    have hv : Bits x y (k+n) := fun i hi => not_not.mp (h i hi.le)
    rw [sum_error,← count_add ha,count_zero hv le_rfl] at ht
    norm_num [tol] at ht
    linarith [le_abs_self ((n:ℝ)/2),show 0 < (n:ℝ) by positivity]
  obtain ⟨i,hi,hh⟩ := first_of_bound (P := differs x y) (fun i hi => not_not.mpr (ha i hi)) he
  unfold gap
  rw [first_eq hh]
  exact ⟨hi,hh⟩

theorem Track.locate (ht : Track x Y D) :
    ∃ B > 0, ∀ᶠ ε in 𝓝[D] 0,
      gap x (Y ε) ∈ Icc (depth x ε) (depth x ε+span B (depth x ε)) ∧
      First (differs x (Y ε)) (gap x (Y ε)) := by
  obtain ⟨B,hB,hb⟩ := ht.tail 3
  refine ⟨B,hB,?_⟩
  filter_upwards [ht.common,hb] with ε ha he
  exact first_gap (k := depth x ε) (fun i hi => ha.2 i (by omega))
    (Nat.ceil_pos.mpr (mul_pos hB (log_size_pos _))) (he _ le_rfl)

theorem Track.lifetime (ht : Track x Y D) :
    Tendsto (fun ε => gap x (Y ε)/horizon ε) (𝓝[D] 0) (𝓝 1) := by
  have hle := nhdsWithin_mono 0 ht.positive
  obtain ⟨B,hB,hb⟩ := ht.locate
  have hl := ht.base.asymptotic.mono_left hle
  have he := ((span_small hB.le).comp ((depth_top x).mono_left hle)).mul hl
  rw [zero_mul] at he
  have hu := hl.add he
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hb,(horizon_top.mono_left hle).eventually (eventually_gt_atTop 0)] with ε hε hp
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hε.1.1) hp.le
  filter_upwards [hb,(horizon_top.mono_left hle).eventually (eventually_gt_atTop 0),
    (depth_top x |>.mono_left hle).eventually (eventually_gt_atTop 0)] with ε hε hp hk
  simp only [Function.comp_apply,horizon]
  rw [div_mul_div_cancel₀ (by positivity : (depth x ε:ℝ) ≠ 0),← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hε.1.2) hp.le

theorem Base.logs (hx : Base x) :
    ∀ᶠ ε in 𝓝[>] 0, 1 ≤ log (m ε) ∧ log (size (depth x ε)) ≤ 2*log (m ε) := by
  filter_upwards [hx.rate.eventually_const_lt (half_lt_self hpos),
    (depth_top x).eventually (eventually_gt_atTop 0),m_top.eventually (eventually_ge_atTop 2),
    m_top.eventually (eventually_ge_atTop (2/h+1)),
    (tendsto_log_atTop.comp m_top).eventually (eventually_ge_atTop 1)] with ε he hk hm hu hl
  have h0 := hpos
  have hp : 0 < m ε := by linarith
  have hh : (depth x ε:ℝ) ≤ 2/h*m ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    rw [lt_div_iff₀ (by positivity : 0 < (depth x ε:ℝ))] at he
    linarith
  have hs : size (depth x ε) ≤ m ε ^ 2 := by
    unfold size
    nlinarith
  have h1 := log_le_log (size_pos _) hs
  rw [log_pow] at h1
  exact ⟨hl,by simpa using h1⟩

open Asymptotics in
theorem Track.prediction (ht : Track x Y D) :
    (fun ε => (gap x (Y ε):ℝ)-alarm x ε) =O[𝓝[D] 0] fun ε => log (m ε) := by
  obtain ⟨B,hB,hb⟩ := ht.locate
  have hle := nhdsWithin_mono 0 ht.positive
  let A := 5/log 2
  have hA : 0 < A := div_pos (by norm_num) log_two_pos
  apply IsBigO.of_bound (2*B+4*A+3)
  filter_upwards [hb,ht.base.scale.filter_mono hle,ht.base.logs.filter_mono hle] with ε he hs hl
  obtain ⟨hu,hv⟩ := he.1
  obtain ⟨ha,hc⟩ := hs.predict.1
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  have hw := Nat.cast_le (α := ℝ) |>.mpr hv
  push_cast at hr hw
  have h1 := (span_bounds hB.le (depth x ε)).2
  have h2 := (span_bounds hA.le (depth x ε)).2
  have h3 := mul_le_mul_of_nonneg_left hl.2 hB.le
  have h4 := mul_le_mul_of_nonneg_left hl.2 hA.le
  unfold A at *
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < log (m ε) by linarith [hl.1]),abs_le]
  constructor <;> linarith only [Nat.cast_le (α := ℝ) |>.mpr ha, Nat.cast_le (α := ℝ) |>.mpr hu,
    hl.1,h1,h2,h3,h4,hr,hw,h3.trans' (mul_nonneg hB.le (log_size_pos _).le),
    h4.trans' (mul_nonneg hA.le (log_size_pos _).le)]

theorem Track.decimal (ht : Track x Y D) :
    Tendsto (fun ε => gap x (Y ε)/(log (1/ε)/log 10)) (𝓝[D] 0) (𝓝 (log 10/h)) := by
  have hu := ht.lifetime.mul_const (log 10/h)
  rw [one_mul] at hu
  apply hu.congr
  intro ε
  have hh := hpos
  rw [one_div,log_inv,horizon,m,div_div_eq_mul_div,div_div_eq_mul_div]
  rw [div_mul_div_comm,mul_assoc,mul_comm h (log 10),← mul_assoc,mul_div_mul_right _ _ hh.ne']

end
end Tidal.Crossover
