import Tidal.Polarity.Segment

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

def band (b c : Bool) (a : Train) (k : ℕ) (t : ℝ) (n : ℕ) :=
  count b c (q a.r) (k+t) n-count b c (q a.r) k n

theorem contribution (h : Chain a x J C) (b c : Bool) (m : ℕ)
    (hk : 1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    band b c a k t (J (m+1)+1)-band b c a k t (J m+1) =
      test c k t (step^[m] (side b 3,x)) := by
  have hj : J m+1 ≤ J (m+1)+1 := Nat.succ_le_succ (h.increasing.monotone (Nat.le_succ m))
  simp only [band,count,← Finset.sum_sub_distrib]
  rw [← Finset.sum_Ico_eq_sub _ hj]
  by_cases he : k ≤ J (m+1)-J m
  · rw [Finset.sum_eq_single (J (m+1)+1-k)]
    · rw [increment h (m := m) (i := J (m+1)+1-k) b c k ht (by omega) (by omega),if_pos (by omega)]
    · intro i hi hne
      obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp hi
      rw [increment h b c k ht hi (Nat.le_of_lt_succ hj),if_neg (by omega)]
    intro hn
    exact (hn (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)).elim
  refine (Finset.sum_eq_zero fun i hi => ?_).trans ?_
  · obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp hi
    rw [increment h b c k ht hi (Nat.le_of_lt_succ hj),if_neg (by omega)]
  rw [offset_test h,if_neg (by simp [he])]

theorem accumulated (h : Chain a x J C) (b c : Bool) (n : ℕ)
    (hk : 1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    band b c a k t (J n+1) = band b c a k t 3 + birkhoffSum step (test c k t) n (side b 3,x) := by
  induction n with
  | zero => simp [h.initial]
  | succ n ih =>
    have he := contribution h b c n hk ht
    rw [birkhoffSum,Finset.sum_range_succ,← add_assoc]
    exact (sub_eq_iff_eq_add'.mp he).trans (congrArg (·+_) ih)

theorem by_era (h : Chain a x J C) (hx : Typical x) (b c : Bool)
    (hk : 1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => band b c a k t (J n+1)/n) atTop
      (𝓝 ((log (k+t)-log k)/(2*log 2))) := by
  have hh := (tendsto_const_div_atTop_nhds_zero_nat (band b c a k t 3)).add
    (frequency hx (side b 3) c hk ht)
  rw [zero_add] at hh
  apply hh.congr
  intro n
  rw [accumulated h b c n hk ht,add_div,formula]
  rfl

end
end Tidal.Polarity
