import Tidal.Scale.Branch
import Tidal.Fan.Target

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {x y z : ℝ} {i n : ℕ}

def triple (x : ℝ) (n : ℕ) :=
  digit x n = 3 ∧ digit x (n+1) = 1 ∧ digit x (n+2) = 3

theorem original (hx : Point x) (hz : z ∈ Ioo (0:ℝ) 1)
    {w : ℝ} (h : w = gaussWord [3,1,3] z) (he : x = branch y n w) :
    triple x n := by
  subst w
  have ha := (common_prefix hx (gaussWord_mem_open_unit [3,1,3] (by simp) hz) he).2
  obtain ⟨h₀,ha⟩ := head (gaussWord_mem_open_unit [1,3] (by simp) hz)
    (by decide : 1 ≤ 3) ha
  obtain ⟨h₁,ha⟩ := head (gaussWord_mem_open_unit [3] (by simp) hz) (le_refl 1) ha
  exact ⟨h₀,h₁,(head hz (by decide : 1 ≤ 3) ha).1⟩

theorem large (hx : Point x) (hu : gaussMap^[i] x < 1/4) : 4 ≤ digit x i := by
  have he := one_div_lt_one_div_of_lt (hx.iter i).1.1 hu
  rw [hx.reciprocal] at he
  by_contra! hn
  have hl : (digit x i:ℝ) ≤ 3 := by exact_mod_cast (show digit x i ≤ 3 by omega)
  linarith [((hx.iter (i+1)).1).2]

theorem right_of_cut (hy : Point y) (hv : gaussMap^[n] y ∈ Ioo (1/4:ℝ) (251/1000)) :
    digit y n = 3 ∧ digit y (n+1) = 1 ∧ 4 ≤ digit y (n+2) := by
  have h₀ := one_div_lt_one_div_of_lt (by norm_num) hv.1
  have h₁ := one_div_lt_one_div_of_lt (hy.iter n).1.1 hv.2
  have ha : digit y n = 3 := by
    rw [digit,Nat.floor_eq_iff (one_div_pos.mpr (hy.iter n).1.1).le]
    push_cast
    constructor <;> linarith
  rw [hy.reciprocal,ha] at h₁
  push_cast at h₁
  have hb : 4/5 < gaussMap^[n+1] y := by linarith
  have h₂ := one_div_lt_one_div_of_lt (by norm_num) hb
  have h₃ := one_div_lt_one_div_of_lt (hy.iter (n+1)).1.1 (hy.iter (n+1)).1.2
  have hc : digit y (n+1) = 1 := by
    rw [digit,Nat.floor_eq_iff (one_div_pos.mpr (hy.iter (n+1)).1.1).le]
    push_cast
    constructor <;> linarith
  refine ⟨ha,hc,large hy ?_⟩
  rw [hy.reciprocal,hc] at h₂
  push_cast at h₂
  linarith

def offset (x : ℝ) (i : ℕ) (y : ℝ) :=
  (-1:ℝ)^i * (y-branch x i (1/4))

theorem crossing (hy : Point y) (h : |offset x n y| < len x n / 2000) :
    Agree n x y ∧ (0 < offset x n y → gaussMap^[n] y ∈ Ioo (1/4:ℝ) (251/1000)) ∧
    (offset x n y < 0 → gaussMap^[n] y < 1/4) := by
  rw [offset,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  obtain ⟨ha,hb⟩ := Fan.branch_near (by norm_num : (0:ℝ)<1/1000)
    (show (1/4:ℝ) ∈ _ from ⟨by norm_num,by norm_num⟩) hy
    (x := x) (n := n) (by linarith only [h])
  have ht := hy.iter n
  have he : branch x n (gaussMap^[n] y) = y := by
    have hm : branch x n = branch y n :=
      congrArg (fun w : GaussWords n => gaussWord w.val) (same_word.mp ha)
    rw [hm]
    exact hy.prefix n
  have hm := prefix_difference x n (by norm_num : (0:ℝ) ≤ 1/4) ht.1.1.le
  rw [he] at hm
  have hp := mul_pos (D_pos x n (by norm_num : (0:ℝ) ≤ 1/4)) (D_pos x n ht.1.1.le)
  rw [offset,hm,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨ha,fun h => ⟨by linarith,by linarith [(abs_lt.mp hb).2]⟩,fun h => by linarith⟩

theorem one (hx : Point x) (hy : Point y) (ha : Agree n z x) (ht : triple x n)
    (hv : |offset z n y| < len z n / 2000) (hh : offset z n y < 0) :
    splitAt x y = n := by
  obtain ⟨hb,_,hc⟩ := crossing hy hv
  have he := large hy (hc hh)
  exact split_eq hx hy (fun i hi => (ha i hi).symm.trans (hb i hi) : Agree n x y)
    (by rw [ht.1]; omega)

theorem three (hx : Point x) (hy : Point y) (ha : Agree n z x) (ht : triple x n)
    (hv : |offset z n y| < len z n / 2000) (hh : 0 < offset z n y) :
    splitAt x y = n+2 := by
  obtain ⟨hb,hc,_⟩ := crossing hy hv
  obtain ⟨h₀,h₁,h₂⟩ := right_of_cut hy (hc hh)
  refine split_eq hx hy ?_ (by rw [ht.2.2]; omega)
  intro i hi
  by_cases he : i < n
  · exact (ha i he).symm.trans (hb i he)
  apply PNat.eq
  rw [hx.nat_digit,hy.nat_digit]
  rcases (show i = n ∨ i = n+1 by omega) with rfl|rfl
  · rw [ht.1,h₀]
  rw [ht.2.1,h₁]

end
end Tidal.Solo
