import Tidal.Subsequence.Flip

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Mixing Fluctuation
open Deviation (Pair bit mbit invariant median)
open scoped ENNReal Classical

def flipRate (b : Bool) (x : ℝ) :=
  if x ∈ J ∧ x ≠ median then P (passes b) x / chance b x else (3:ℝ)/5

theorem m_flipRate (b : Bool) : Measurable (flipRate b) :=
  Measurable.ite (measurableSet_Ioo.inter (measurableSet_singleton median).compl)
    ((passes_test b).image.meas.div (m_chance b)) measurable_const

theorem flipRate_bounds (b : Bool) (x : ℝ) :
    flipRate b x ∈ Icc (3/5:ℝ) (13/20) := by
  unfold flipRate
  split
  next h =>
    have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (chance_bounds b x).1
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    cases b
    · exact near_flip h.1 h.2
    exact tail_flip h.1
  norm_num

def odds (b : Bool) (x : ℝ) :=
  if bit x = b then 1-flipRate b (gaussMap x) else flipRate (!b) (gaussMap x)

theorem m_odds (b : Bool) : Measurable (odds b) :=
  Measurable.ite (measurableSet_eq_fun mbit measurable_const)
    (measurable_const.sub ((m_flipRate b).comp measurable_gaussMap))
    ((m_flipRate _).comp measurable_gaussMap)

theorem odds_bounds (b : Bool) (x : ℝ) : odds b x ∈ Icc (7/20:ℝ) (13/20) := by
  obtain ⟨h₁,h₂⟩ := flipRate_bounds b (gaussMap x)
  obtain ⟨h₃,h₄⟩ := flipRate_bounds (!b) (gaussMap x)
  unfold odds
  split <;> constructor <;> linarith

theorem odds_mem (b : Bool) (x : ℝ) : odds b x ∈ I := by
  obtain ⟨h₁,h₂⟩ := odds_bounds b x
  constructor <;> linarith

def Alike (x y : ℝ) := bit x = bit y ∧ gaussMap x = gaussMap y

theorem Alike.refl (x : ℝ) : Alike x x := ⟨rfl,rfl⟩

def Consistent (f : ℝ → ℝ) := ∀ x y, Alike x y → f x = f y

variable {x : ℝ} {f : ℝ → ℝ}

theorem flip_average (hf : Consistent f) (hx : x ∈ J) (hn : x ≠ median) (b : Bool) :
    HasSum (fun j => let v := branch j x
      weight j x * ((passes b v - flag b v * flipRate b (gaussMap v)) * f v)) 0 := by
  have hi : x ∈ I := Ioo_subset_Icc_self hx
  let i := if b then 2 else 0
  have he : bit (branch i x) = b := by
    cases b <;> simp [i,false_branch hx,yes_branch hx,firstYes]
    split <;> decide
  have hh := (((passes_test b).sum hi).sub
    (((flag_test b).sum hi).mul_right (flipRate b x))).mul_right (f (branch i x))
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (chance_bounds b x).1
  have ht : P (flag b) x * flipRate b x = P (passes b) x := by
    rw [flipRate,if_pos ⟨hx,hn⟩,show P (flag b) x = chance b x by simp [chance,hx]]
    exact mul_div_cancel₀ _ hp.ne'
  rw [ht,sub_self,zero_mul] at hh
  convert! hh using 1
  ext j
  dsimp only
  rw [branch_gauss hx]
  by_cases hj : bit (branch j x) = b
  · rw [hf _ (branch i x) ⟨hj.trans he.symm,by rw [branch_gauss hx,branch_gauss hx]⟩]
    ring
  simp [passes,flag,hj]

theorem given_bits (b : Bool) (hm : Measurable f) (hu : ∀ x, f x ∈ I) (hf : Consistent f) :
    (∫ x, flag b x * f (gaussMap x) ∂γ) = ∫ x, odds b x * f x ∂γ := by
  rw [toss b hm hu]
  have ha : Test (fun x => chance b x * f x) :=
    ⟨(m_chance b).mul hm,fun _ _ => ⟨mul_nonneg (chance_mem _ _).1 (hu _).1,
      mul_le_one₀ (chance_mem _ _).2 (hu _).1 (hu _).2⟩⟩
  have hb : Test (fun x => odds b x * f x) :=
    ⟨(m_odds b).mul hm,fun _ _ => ⟨mul_nonneg (odds_mem _ _).1 (hu _).1,
      mul_le_one₀ (odds_mem _ _).2 (hu _).1 (hu _).2⟩⟩
  rw [← stationary ha 1,← stationary hb 1]
  refine integral_congr_ae ?_
  have hn : ∀ᵐ x ∂γ, x ≠ median := by simp [ae_iff]
  filter_upwards [ae_gaussMeasure_mem_unit,hn] with x hx hn
  have hi : x ∈ I := Ioo_subset_Icc_self hx
  apply sub_eq_zero.mp
  apply ((ha.sum hi).sub (hb.sum hi)).unique
  have ht := (flip_average hf hx hn (!b)).sub (flip_average hf hx hn b)
  rw [sub_zero] at ht
  convert ht using 1
  ext j
  have hp := chance_sum (branch j x)
  have heq : chance false (branch j x) = 1-chance true (branch j x) := by linarith
  cases b <;> cases he : bit (branch j x) <;> simp [he,odds,passes,flag,heq] <;> ring

theorem previous (x y : ℝ) :
    odds (!bit y) x ≤ if bit x = bit y then 13/20 else 2/5 := by
  split
  · exact (odds_bounds _ x).2
  rename_i h
  have he : bit x = !bit y := by
    cases ha : bit x <;> cases hb : bit y <;> simp_all
  rw [odds,if_pos he]
  linarith only [(flipRate_bounds (!bit y) (gaussMap x)).1]

theorem pair_odds (x y : ℝ) :
    odds true x * odds true y + odds false x * odds false y ≤
      if bit x = bit y then 109/200 else 12/25 := by
  let p x := 2*flipRate (bit x) (gaussMap x)-1
  have h (x) : p x ∈ Icc (1/5:ℝ) (3/10) := by
    obtain ⟨ha,hb⟩ := flipRate_bounds (bit x) (gaussMap x)
    dsimp [p]
    constructor <;> linarith
  have hu := mul_le_mul (h x).2 (h y).2 ((show (0:ℝ) ≤ 1/5 by norm_num).trans (h y).1)
    (by norm_num)
  have hl := mul_le_mul (h x).1 (h y).1 (by norm_num)
    ((show (0:ℝ) ≤ 1/5 by norm_num).trans (h x).1)
  cases ha : bit x <;> cases hb : bit y <;>
    simp [p,odds,ha,hb] at hl hu ⊢ <;> linarith

end
end Tidal.Subsequence
