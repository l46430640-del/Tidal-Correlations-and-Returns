import Tidal.Recurrence.Divergence

open Set Filter Topology Real
namespace Tidal.Recurrence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped Classical ENNReal

/-! One null set suffices for the entire family of power laws. -/

def gap (p : Pair) (i : ℕ) := |(moves i i p).1-(moves i i p).2|

structure Trial (w : ℕ → ℝ) (p : Pair) : Prop where
  far : Summable w → ∀ᶠ i in atTop, w i < gap p i
  near : ¬Summable w → ∀ c > 0, ∃ᶠ i in atTop, moves i i p ∈ zone (c*w i)

theorem zone_mono {a b : ℝ} (h : a ≤ b) : zone a ⊆ zone b := fun _ h' =>
  ⟨h'.1,h'.2.trans h⟩

theorem trial {w : ℕ → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂area, Trial w p := by
  by_cases hs : Summable w
  · filter_upwards [convergent (fun i => (hw i).1) hs] with p hp
    exact ⟨fun _ => hp,fun h => (h hs).elim⟩
  let d (n : ℕ) := min (1/8:ℝ) (1/(n+1:ℝ))
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have he (n : ℕ) : ∀ᵐ p ∂area, ∃ᶠ i in atTop, moves i i p ∈ zone (d n*w i) := by
    apply divergent (r := fun i => d n*w i)
    · intro i
      exact ⟨mul_nonneg (hd _).le (hw i).1,(mul_le_of_le_one_right
        (hd _).le (hw i).2).trans (min_le_left _ _)⟩
    exact mt (summable_mul_left_iff (hd n).ne').mp hs
  filter_upwards [ae_all_iff.mpr he] with p hp
  refine ⟨fun h => (hs h).elim,fun _ c hc => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  exact (hp n).mono fun i hi => zone_mono (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans hn.le) (hw i).1) hi

def power (a : ℝ) (i : ℕ) : ℝ := 1/((i:ℝ)+1)^a

theorem power_mem {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    power a i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold power; positivity,one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_rpow (by simp) ha) |>.trans_eq (by norm_num)⟩

theorem power_sum (a : ℝ) : Summable (power a) ↔ 1 < a := by
  unfold power
  simpa only [Nat.cast_add_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^a) 1).trans Real.summable_one_div_nat_rpow

theorem decreasing {a b : ℝ} (h : a ≤ b) (i : ℕ) : power b i ≤ power a i :=
  one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le (by simp) h)

structure Typical (p : Pair) : Prop where
  separate : ∀ᶠ i in atTop, 1/(10:ℝ)^(i+1) < gap p i
  powers : ∀ a : ℝ, Trial (power a) p

theorem typical : ∀ᵐ p ∂area, Typical p := by
  let z (n : ℕ) := 1+1/(n+1:ℝ)
  have hz (n : ℕ) : 1 < z n := by unfold z; exact lt_add_of_pos_right _ (by positivity)
  have he : Summable (fun i : ℕ => 1/(10:ℝ)^(i+1)) := by
    simp_rw [one_div,← inv_pow]
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [convergent (fun i => by positivity) he,trial (power_mem zero_le_one),
    ae_all_iff.mpr fun n => trial (power_mem (zero_le_one.trans (hz n).le))] with p hp ht hh
  refine ⟨hp,fun a => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ((power_sum a).mp h))
    have hm : z n ≤ a := by unfold z; linarith
    exact ((hh n).far ((power_sum _).mpr (hz n))).mono fun i hi => (decreasing hm i).trans_lt hi
  intro h c hc
  have ha : a ≤ 1 := le_of_not_gt (mt (power_sum _).mpr h)
  exact (ht.near (by simp [power_sum]) c hc).mono fun i hi =>
    zone_mono (mul_le_mul_of_nonneg_left (decreasing ha i) hc.le) hi

end
end Tidal.Recurrence
