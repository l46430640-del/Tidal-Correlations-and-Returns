import Tidal.Echo.Insertion
import Tidal.Watch.Certify
import Tidal.Watch.Readout

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)

def row (x : ℝ) (j : ℕ) := (bits x j,digit x j)

def same (x y : ℝ) (n : ℕ) := ∀ j ≤ n, row x j = row y j

variable {x y z u v r t : ℝ} {n : ℕ}

theorem shift (x : ℝ) (j : ℕ) : row x (j+1) = row (gaussMap x) j :=
  Prod.ext (Echo.next_bit ..) (Echo.next_digit ..)

/-- Include rational endpoints. The value zero can only have digit zero,
and that digit is impossible at all other points of [0,1). -/
theorem inner (hx : 0 ≤ x) (hy : y < 1) (hz : z ∈ Icc x y)
    (he : row x 0 = row y 0) :
    row x 0 = row z 0 ∧ gaussMap z ∈ Icc (gaussMap y) (gaussMap x) := by
  have hb : bit x = bit y := congrArg Prod.fst he
  have hd : ⌊1/x⌋₊ = ⌊1/y⌋₊ := congrArg Prod.snd he
  obtain ⟨hl,hu⟩ := hz
  rcases hx.eq_or_lt with rfl|hp
  · have he : y = 0 := by
      by_contra hn
      have hy' := (hl.trans hu).lt_of_ne (Ne.symm hn)
      have ht : 0 < ⌊1/y⌋₊ := Nat.floor_pos.mpr (one_le_div hy' |>.mpr hy.le)
      simp only [div_zero,Nat.floor_zero] at hd
      exact ht.ne hd
    subst y
    obtain rfl := le_antisymm hu hl
    exact ⟨rfl,le_rfl,le_rfl⟩
  have hz := hp.trans_le hl
  have hy' := hz.trans_le hu
  have h₁ := one_div_le_one_div_of_le hp hl
  have h₂ := one_div_le_one_div_of_le hz hu
  have hf := le_antisymm (hd.le.trans (Nat.floor_mono h₂)) (Nat.floor_mono h₁)
  constructor
  · refine Prod.ext ?_ hf
    change bit x = bit z
    simp only [bit,decide_eq_decide] at hb ⊢
    exact ⟨fun h => hu.trans_lt (hb.mp h),hl.trans_lt⟩
  unfold gaussMap Int.fract
  rw [← Int.natCast_floor_eq_floor (one_div_pos.mpr hz).le,
    ← Int.natCast_floor_eq_floor (one_div_pos.mpr hp).le,
    ← Int.natCast_floor_eq_floor (one_div_pos.mpr hy').le,← hf,← hd]
  exact ⟨sub_le_sub_right h₂ _,sub_le_sub_right h₁ _⟩

theorem between (hx : 0 ≤ x) (hy : y < 1) (hz : z ∈ Icc x y)
    (he : same x y n) : same x z n := by
  induction n generalizing x y z with
  | zero =>
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact (inner hx hy hz (he 0 le_rfl)).1
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := inner hx hy hz (he 0 (by omega))
    rintro (_|j) hj
    · exact h₁
    have hu : same (gaussMap y) (gaussMap x) n := by
      intro i hi
      rw [← shift,← shift]
      exact (he _ (by omega)).symm
    rw [shift,shift,← hu _ (by omega)]
    exact ih (Int.fract_nonneg _) (Int.fract_lt_one _) h₂ hu j (by omega)

/-- The test reads only the two ends of a closed error interval. -/
def certain (x r : ℝ) (n : ℕ) :=
  0 < x-r ∧ x+r < 1 ∧ same (x-r) (x+r) n

theorem certain_iff (hr : 0 ≤ r) :
    certain x r n ↔ ∀ z, |z-x| ≤ r → Matches x z n := by
  have hl : |x-r-x| ≤ r := abs_le.mpr (by constructor <;> linarith)
  have hu : |x+r-x| ≤ r := abs_le.mpr (by constructor <;> linarith)
  constructor
  · rintro ⟨hx,hy,he⟩ z hz
    have h : z ∈ Icc (x-r) (x+r) := by rw [abs_le] at hz; constructor <;> linarith
    refine ⟨⟨hx.trans_le h.1,h.2.trans_lt hy⟩,fun j hj => ?_⟩
    exact Prod.mk.inj (((between hx.le hy h he) _ hj).symm.trans
      (between hx.le hy (show x ∈ Icc (x-r) (x+r) by constructor <;> linarith) he _ hj))
  intro h
  refine ⟨(h _ hl).1.1,(h _ hu).1.2,fun j hj => ?_⟩
  exact Prod.ext (((h _ hl).2 j hj).1.trans ((h _ hu).2 j hj).1.symm)
    (((h _ hl).2 j hj).2.trans ((h _ hu).2 j hj).2.symm)

/-- A finite stopping rule even if the two central readings coincide. -/
theorem finite (hr : 0 < r) (he : certain x r (2*n)) : 2*n*log 2 < -log r := by
  obtain ⟨y,hy,hy₁,hy₂⟩ := exists_irrational_btwn (show x-r < x-r/2 by linarith)
  obtain ⟨z,hz,hz₁,hz₂⟩ := exists_irrational_btwn (show x+r/2 < x+r by linarith)
  have hm := (certain_iff hr.le).mp he
  have hs := hm y (abs_le.mpr (by constructor <;> linarith))
  have ht := hm z (abs_le.mpr (by constructor <;> linarith))
  have hp : r < len y (2*n) := by
    apply lt_of_lt_of_le (b := |y-z|) (lt_of_lt_of_le (by linarith) (neg_le_abs _))
    apply Watch.diameter ⟨hs.1,hy⟩ ⟨ht.1,hz⟩
    intro i hi
    apply PNat.eq
    exact congrArg (max 1) (((hs.2 i hi.le).2).trans ((ht.2 i hi.le).2).symm)
  have hq := Q_growth y 0 n
  rw [show Q y 0 = 1 from rfl,mul_one,zero_add] at hq
  have hv := log_le_log (by positivity) hq
  rw [log_pow] at hv
  linarith only [hv,(log_len y (2*n)).1,log_lt_log hr hp]

end
end Tidal.Alert
