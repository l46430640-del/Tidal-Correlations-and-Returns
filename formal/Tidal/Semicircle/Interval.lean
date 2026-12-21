import Tidal.Semicircle.Circle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

theorem adjacent (ht : t ∈ leg w i) (he : η ∈ Icc (0:ℝ) 1)
    (hs : cosh (w.o.s t)^2 ≤ w.d i*η^2) :
    ∃ j ∈ Icc i (i+1), Sector w j t η := by
  have hb (k : ℕ) (hk : i ≤ k) (hx : t ∈ arc w k) : Sector w k t η :=
    ⟨hx,he,hs.trans (mul_le_mul_of_nonneg_right (w.o.amp_le (w.starts i)
      (le_min ((zeroes w).monotone hk) ht.1)) (sq_nonneg η))⟩
  rcases le_total t (crest w i) with h|h
  · exact ⟨i,left_mem_Icc.mpr (Nat.le_succ _),hb _ le_rfl ⟨(left w i).2.trans ht.1,h⟩⟩
  exact ⟨_,right_mem_Icc.mpr (Nat.le_succ _),hb _ (Nat.le_succ _)
    ⟨by rwa [begin_succ],ht.2.trans (contains w (i+1)).2⟩⟩

theorem inside (x : ℝ) : cosh x ≤ exp |x| := by
  rw [← cosh_abs,sinh_add_cosh |x| |>.symm]
  exact le_add_of_nonneg_left (sinh_nonneg_iff.mpr (abs_nonneg _))

theorem width (ht : t ∈ leg w i) (hb : 0 ≤ b)
    (hs : |w.o.s t|+b ≤ log (w.d i)/2) :
    ∃ j ∈ Icc i (i+1), Sector w j t (exp (-b)) := by
  refine adjacent ht ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [hb])⟩ ?_
  refine (pow_le_pow_left₀ (cosh_pos _).le (inside _) 2).trans ?_
  have hd : 0 < w.d i := w.o.amp_pos (w.starts i)
  rw [sq,sq,← exp_add,← exp_add]
  conv_rhs => lhs; rw [← exp_log hd]
  rw [← exp_add,exp_le_exp]
  linarith only [hs]

def precision (T : ℝ) := T^2*exp (-(3*T/4))

theorem precise (hh : t^2 ≤ exp (t/2)) :
    precision t ∈ Icc (0:ℝ) (exp (-(t/4))) := by
  refine ⟨by unfold precision; positivity,?_⟩
  rw [precision,show exp (-(t/4)) = exp (t/2)*exp (-(3*t/4)) by rw [← exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

/-- No bound on the time of the next zero or on the twist is needed. -/
theorem quarter (ht : t ∈ leg w i) (hT : 0 ≤ w.T i) (hv : 1 ≤ w.v i*w.T i^2)
    (hh : w.T i^2 ≤ exp (w.T i/2)) (hs : |w.o.s t| ≤ w.T i/4) :
    ∃ j ∈ Icc i (i+1), Sector w j t (precision (w.T i)) := by
  obtain ⟨h₁,h₂⟩ := precise hh
  refine adjacent ht ⟨h₁,h₂.trans (exp_le_one_iff.mpr (by linarith only [hT]))⟩ ?_
  rw [w.d_eq,← mul_pow]
  refine pow_le_pow_left₀ (cosh_pos _).le (((inside _).trans (exp_le_exp.mpr hs)).trans ?_) 2
  rw [precision,exp_neg,div_inv_eq_mul,mul_mul_mul_comm,
    ← exp_add,show w.T i+-(3*w.T i/4) = w.T i/4 by ring]
  exact le_mul_of_one_le_left (exp_pos _).le hv

theorem central :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (w : Train) (i : ℕ) (t : ℝ), t ∈ leg w i → 0 ≤ w.T i →
      1 ≤ w.v i*w.T i^2 → w.T i^2 ≤ exp (w.T i/2) → |w.o.s t| ≤ w.T i/4 →
      ∃ j ∈ Icc i (i+1), t ∈ arc w j ∧ ∃ c s, Principal w.o t c s ∧
        Sharp w j t c s (precision (w.T i)) L := by
  obtain ⟨L,hL,he⟩ := uniform
  refine ⟨L,hL,?_⟩
  intro w i t ht hT hv hh hs
  obtain ⟨j,hj,h⟩ := quarter ht hT hv hh hs
  exact ⟨_,hj,h.time,he _ _ _ _ h⟩

end
end Tidal.Semicircle
