import Tidal.Fan.Choices
import Tidal.Science.Main

open Set Filter Topology Real
namespace Tidal.Pattern
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits Logbook Marginal)
open Echo (splitAt)
open Watch (time)
open Streak (Sign side)

variable {x y : ℝ} {i n k a : ℕ}

/-- Use the alphabet 1,...,a. Reserve a+1 for the first record. -/
def run (x : ℝ) (a k i : ℕ) := ∀ j < k, digit x (i+j) = a+1
def center (a : ℕ) := gaussCode (fun _ => ⟨a+1,Nat.succ_pos a⟩)

theorem center_digit (a i : ℕ) : digit (center a) i = a+1 :=
  digit_code (fun _ => ⟨a+1,Nat.succ_pos a⟩) i

theorem code_point (a : ℕ → ℕ+) : Point (gaussCode a) :=
  ⟨cyl_sub (gaussPrefixWord a 0) (gaussCode_mem_cylinder a 0),gaussCode_irrational a⟩

theorem run_iff (hx : Point x) :
    run x a k i ↔ gaussMap^[i] x ∈ cyl (center a) k := by
  have hc : Point (center a) := code_point _
  have ht := hx.iter i
  have he (j : ℕ) : digit (gaussMap^[i] x) j = digit x (i+j) := by
    rw [digit,digit,add_comm i,Function.iterate_add_apply]
  constructor
  · intro h
    have hm : Agree k (gaussMap^[i] x) (center a) := by
      intro j hj
      apply PNat.eq
      rw [ht.nat_digit,hc.nat_digit,he,center_digit,h _ hj]
    rw [cyl,← same_word.mp hm]
    exact ht.mem k
  intro h j hj
  rw [← he,Streak.matching ht hc (same_word.mpr (ht.eq_word h)) hj,center_digit]

def chance (a k : ℕ) := gaussMass k (word (center a) k)
theorem chance_pos (a k : ℕ) : 0 < chance a k := mass_pos _

theorem normal {A C : ℝ} {b : Logbook A C x} (hx : Point x) (hb : Marginal b) (a k : ℕ) :
    Tendsto (Letter.together (run x a k) (run x a k)) atTop (𝓝 (chance a k)) := by
  refine (hb.lengths k (word (center a) k)).congr fun N => ?_
  simp only [Letter.distribution,Letter.together,b.cylinder hx,run_iff hx,cyl,and_self,
    div_eq_mul_inv,mul_comm (N:ℝ)⁻¹]

/-- A pair of successive positions suffices to get either prescribed
orientation for the inverse branch. -/
theorem choose_parity {σ : ℝ} (hs : Sign σ) (i : ℕ) :
    ∃ n ∈ Icc (i+1) (i+2), side σ n = 1 := by
  rcases hs.side (i+1) with h|h
  · exact ⟨_,⟨le_rfl,by omega⟩,h⟩
  exact ⟨i+2,⟨by omega,le_rfl⟩,by
    rw [side,show i+2 = (i+1)+1 from rfl,pow_succ,← mul_assoc,← side,h]; norm_num⟩

/-- Make a positive digit word, completing it by ones. -/
def message (w : Fin k → Fin a) (i : ℕ) : ℕ+ :=
  if hi : i < k then ⟨(w ⟨i,hi⟩).val+1,Nat.succ_pos _⟩ else 1

def target (w : Fin k → Fin a) := gaussCode (message w)

theorem target_point (w : Fin k → Fin a) : Point (target w) := code_point _

theorem symbol (w : Fin k → Fin a) (j : Fin k) :
    digit (target w) j = (w j).val+1 := by
  simp [target,digit_code,message,j.isLt]

theorem target_side (hn : digit x n = a+1)
    (hk : 0 < k) (w : Fin k → Fin a) :
    gaussMap^[n] x < target w := by
  have ht := target_point w
  apply lt_of_not_ge
  intro he
  have hd : digit x n ≤ digit (target w) 0 :=
    Nat.floor_mono (one_div_le_one_div_of_le ht.1.1 he)
  have hw := symbol w ⟨0,hk⟩
  simp only at hw
  have hv := (w ⟨0,hk⟩).isLt
  omega

theorem protected_word (w : Fin k → Fin a) :
    ∃ ρ > 0, target w ∈ Icc ρ (1-ρ) ∧ ∀ y, Point y → |y-target w| < ρ →
      ∀ j : Fin k, digit y j = (w j).val+1 := by
  have ht := target_point w
  obtain ⟨hp,he⟩ := ht.1
  let r := exp (-Entropy.sum (target w) (k+2)) / 4
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min (target w) (min (1-target w) r),lt_min hp (lt_min (sub_pos.mpr he) hr),
    ⟨min_le_left ..,le_sub_comm.mp (min_le_of_right_le (min_le_left ..))⟩,fun y hy hh j => ?_⟩
  have hs : |target w-y| < r := by rw [abs_sub_comm]; exact (lt_min_iff.mp (lt_min_iff.mp hh).2).2
  have ha : y ∈ cyl (target w) k :=
    Watch.Horizon.inside ht ((lt_div_iff₀' (by norm_num : (0:ℝ)<4)).mp hs)
  rw [Streak.matching hy ht (same_word.mpr (hy.eq_word ha)) j.isLt,symbol]

end
end Tidal.Pattern
