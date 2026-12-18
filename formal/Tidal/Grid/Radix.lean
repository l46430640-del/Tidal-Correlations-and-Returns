import Tidal.Grid.Cells

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section

variable {R n d : ℕ} {x y u r : ℝ}

/-- The integers returned by truncation and by rounding to nearest. -/
def display (R d : ℕ) (x : ℝ) : ℤ × ℤ :=
  (⌊(R:ℝ)^d*x⌋,⌊(R:ℝ)^d*x+1/2⌋)

def places (R : ℕ) (u : ℝ) := ⌈u/log R⌉₊

private theorem positive (hR : 1 < R) : 0 < (R:ℝ) :=
  one_pos.trans (by exact_mod_cast hR : (1:ℝ) < R)

theorem enough (hR : 1 < R) (u : ℝ) : exp u ≤ (R:ℝ)^places R u := by
  have hp : 0 < log R := log_pos (by exact_mod_cast hR)
  rw [← log_le_log_iff (exp_pos _) (pow_pos (positive hR) _),log_exp,log_pow]
  exact (div_le_iff₀ hp).mp (Nat.le_ceil _)

theorem bounded (hR : 1 < R) (hu : 0 ≤ u) : (R:ℝ)^places R u ≤ R*exp u := by
  have hp : 0 < log R := log_pos (by exact_mod_cast hR)
  have hq := Nat.ceil_lt_add_one (div_nonneg hu hp.le)
  rw [← log_le_log_iff (pow_pos (positive hR) _) (mul_pos (positive hR) (exp_pos _)),
    log_mul (positive hR).ne' (exp_pos _).ne',log_exp,log_pow,places]
  linarith only [mul_le_mul_of_nonneg_right hq.le hp.le,div_mul_cancel₀ u hp.ne']

theorem accuracy (hR : 1 < R) (x u : ℝ) :
    let d := places R u
    let A := (R:ℝ)^d
    |((display R d x).1:ℝ)/A-x| ≤ exp (-u) ∧
    |((display R d x).2:ℝ)/A-x| ≤ exp (-u)/2 := by
  intro d A
  have hp : 0 < A := pow_pos (positive hR) _
  have hs : 1/A ≤ exp (-u) := by
    rw [exp_neg,one_div]; exact inv_anti₀ (exp_pos _) (enough hR u)
  have ht (v : ℝ) : x+(v-1)/A < (⌊A*x+v⌋:ℝ)/A ∧ (⌊A*x+v⌋:ℝ)/A ≤ x+v/A := by
    rw [lt_div_iff₀ hp,div_le_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    constructor <;> linarith only [Int.floor_le (A*x+v),Int.lt_floor_add_one (A*x+v)]
  have hl := ht 0
  have hu := ht (1/2)
  rw [add_zero,zero_div,add_zero,zero_sub,neg_div] at hl
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,neg_div,
    show (1/2:ℝ)/A = 1/A/2 by ring] at hu
  change |(⌊A*x⌋:ℝ)/A-x| ≤ _ ∧ |(⌊A*x+1/2⌋:ℝ)/A-x| ≤ _
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem constant (hR : 1 < R) (hd : d ≤ n)
    (hx : x ∉ edge (2*(R:ℝ)^n) r) (hy : |x-y| ≤ r) (t : ℤ) :
    ⌊(R:ℝ)^d*x+t/2⌋ = ⌊(R:ℝ)^d*y+t/2⌋ := by
  have hp := positive hR
  have he (j : ℤ) : |x-((j:ℝ)-t/2)/R^d| > r := by
    apply lt_of_not_ge
    intro h
    apply hx
    refine ⟨(2*j-t)*(R:ℤ)^(n-d),?_⟩
    push_cast
    have hh : (R:ℝ)^n = (R:ℝ)^(n-d)*(R:ℝ)^d := by rw [← pow_add,Nat.sub_add_cancel hd]
    rw [hh,show (2*(j:ℝ)-t)*R^(n-d)/(2*((R:ℝ)^(n-d)*R^d)) =
      ((j:ℝ)-t/2)/R^d by field_simp]
    exact h
  have hl (j : ℤ) : j ≤ ⌊(R:ℝ)^d*x+t/2⌋ ↔ j ≤ ⌊(R:ℝ)^d*y+t/2⌋ := by
    have ha := abs_le.mp hy
    rw [Int.le_floor,Int.le_floor,← sub_le_iff_le_add,← sub_le_iff_le_add,
      mul_comm _ x,mul_comm _ y,← div_le_iff₀ (pow_pos hp _),← div_le_iff₀ (pow_pos hp _)]
    rcases lt_abs.mp (he j) with h|h
    · exact iff_of_true (by linarith) (by linarith)
    exact iff_of_false (by linarith) (by linarith)
  exact le_antisymm ((hl _).mp le_rfl) ((hl _).mpr le_rfl)

theorem fixed (hR : 1 < R) (hd : d ≤ n)
    (hx : x ∉ edge (2*(R:ℝ)^n) r) (hy : |x-y| ≤ r) :
    display R d x = display R d y := by
  exact Prod.ext (by simpa only [display,Int.cast_zero,zero_div,add_zero] using constant hR hd hx hy 0)
    (by simpa only [display,Int.cast_one] using constant hR hd hx hy 1)

end
end Tidal.Grid
