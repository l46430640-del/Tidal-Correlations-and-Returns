import Tidal.Watch.Horizon

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {S : Set ℝ}

/-- A logarithmic number of extra positions suffices for the median,
uniformly over all terminal positions, even the first few. -/
theorem Regular.guard (hr : Regular S) :
    ∃ K > 0, ∀ x ∈ S, ∀ a g : ℕ, a ≤ g → ∀ y : ℝ,
      |y-gaussMap^[a] x| ≤ exp (time x a-time x g-K*log (size g)) →
      Horizon.Matches (gaussMap^[a] x) y (g-a) := by
  obtain ⟨C,hC,hc⟩ := hr.increment
  obtain ⟨B,hB,hb⟩ := hr.blocks _ (half_pos (sub_pos.mpr Horizon.speed))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have h₂ := log_two_pos
  let D := B+1+((N:ℝ)+3)/log 2
  refine ⟨C*D+5,by unfold D; positivity,?_⟩
  intro x hx a g hag y hy
  let j := N+span B g
  have h₁ := hr.point _ hx
  have hj : B*log (size g) ≤ j :=
    (span_bounds hB.le g).1.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have hp : 0 < (j:ℝ) := (mul_pos hB (log_size_pos _)).trans_le hj
  have hs := (abs_le.mp (hN j (Nat.le_add_right ..) _ hx g hj)).1
  have hl : log 2 ≤ log (size g) := log_le_log (by norm_num) (size_le _)
  have hu : (j:ℝ)+2+log (size g) ≤ D*log (size g) := by
    have ht : (N:ℝ)+3 ≤ ((N:ℝ)+3)/log 2*log (size g) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
      gcongr
    unfold D j
    push_cast
    linarith only [(span_bounds hB.le g).2,ht]
  apply Horizon.certify (h₁.iter _) (k := g-a+j) (Nat.lt_add_of_pos_right (by exact_mod_cast hp))
  · unfold sum
    rw [birkhoffSum_add,add_sub_cancel_left,← Function.iterate_add_apply,Nat.sub_add_cancel hag,
      Nat.cast_add,add_sub_cancel_left]
    unfold sum at hs
    linarith only [hs,mul_lt_mul_of_pos_right Horizon.speed hp]
  have hf := (hc _ hx g (j+2)).trans (mul_le_mul_of_nonneg_left
    (by push_cast; exact hu : ((j+2:ℕ):ℝ)+log (size g) ≤ D*log (size g)) hC)
  have he : sum x (g+(j+2)) = sum x a + sum (gaussMap^[a] x) (g-a+j+2) := by
    nth_rw 1 [show g+(j+2) = a+(g-a+j+2) by omega]
    exact birkhoffSum_add ..
  rw [abs_sub_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [show (4:ℝ) = exp (2*log 2) by rw [two_mul,exp_add,exp_log (by norm_num)]; norm_num,
    ← exp_add,exp_lt_exp]
  unfold time
  linarith only [h₂,hl,hf,he,(h₁.logQ a).1,(h₁.logQ (g+(j+2))).2]

theorem price {x : ℝ} (hx : Point x) (a n : ℕ) :
    log (len (gaussMap^[a] x) n) ≤ time x a-time x (a+n)+3*log 2 := by
  have h₁ := (hx.logQ (a+n)).1
  have h₂ := (hx.logQ a).2
  have he : sum x (a+n) = sum x a+sum (gaussMap^[a] x) n := birkhoffSum_add ..
  unfold time
  linarith only [he,h₁,h₂,(abs_le.mp ((hx.iter a).information n)).1]

/-- Converse for either common prefix: a coarser report contains
a whole cylinder. -/
theorem Readout.ceiling {ι : Type*} {F : ℝ → ℕ → ι} {x r M : ℝ} {a n : ℕ}
    (hf : Readout F) (hx : Point x) (hr : |r-gaussMap^[a] x| ≤ 3/2*exp (-M))
    (hm : M+4*log 2 ≤ time x (a+n)-time x a) :
    common F r (exp (-M)) ≤ n := by
  have he : len (gaussMap^[a] x) n ≤ exp (-M)/2 := by
    rw [← log_le_log_iff (len_pos _ _) (by positivity),
      log_div (exp_pos _).ne' two_ne_zero,log_exp]
    linarith only [price hx a n,hm]
  obtain ⟨j,hj,hd⟩ := hf.diff (hx.iter a) hr he
  exact (Nat.sInf_le hd).trans hj

end
end Tidal.Watch
