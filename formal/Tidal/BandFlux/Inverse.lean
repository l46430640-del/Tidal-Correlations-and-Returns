import Tidal.BandFlux.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


open Turn.State

theorem balances {a r w m f : ℝ} (hw : 0 < w)
    (hn : 2*m*(1+w) = a*(1+r^2*w)) (hf : f*(1+w)^2 = (a*(1-r^2))^2*w) :
    2*m*(a*(1+r^2)-2*m) = (a*r)^2 + f := by
  apply mul_right_cancel₀ (show (1+w)^2 ≠ 0 by positivity)
  calc
    _ = (2*m*(1+w)) * (a*(1+r^2)*(1+w) - 2*m*(1+w)) := by ring
    _ = _ := by rw [hn,add_mul,hf]; ring

theorem values (h : Good u) :
    2*Turn.State.h (atZero u) = |u 1| * (1+u 2^2) ∧
    2*gap (atZero u) = |u 1| * (1-u 2^2) := by
  have ha : speed (atZero u) = |u 1| * u 2 := by
    change |u 1*u 2| = _
    rw [abs_mul,abs_of_pos h.2.1]
  have ht : 2*Turn.State.h (atZero u) = |u 1| * (1+u 2^2) := by
    obtain ⟨h₁,h₂⟩ := parameters h
    have hm := balances (exp_pos _) h₁ h₂
    have hc := zero_eq (x := atZero u) rfl
    rw [ha] at hc
    apply mul_left_cancel₀ (show n (atZero u) ≠ 0 from (exp_pos _).ne')
    linarith only [hc,hm]
  refine ⟨ht,?_⟩
  have hg := (gap_sq (x := atZero u) rfl).1
  rw [ha] at hg
  have hh : 0 < |u 1| * (1-u 2^2) := mul_pos (abs_pos.mpr h.1) h.small
  have hp : 0 ≤ gap (atZero u) := sqrt_nonneg _
  exact (sq_eq_sq₀ (by positivity) hh.le).mp
    (by linarith only [hg,congrArg (fun t : ℝ => t^2) ht])

theorem inverse (h : Good u) : coordinates (atZero u) = u := by
  obtain ⟨hh,hg⟩ := values h
  have hr : reading (atZero u) = u 2 := by
    change |u 1*u 2| / root (atZero u) = _
    rw [div_eq_iff (root_pos _).ne',abs_mul,abs_of_pos h.2.1,
      show root (atZero u) = |u 1| from by unfold root; linarith]
    ring
  ext i
  fin_cases i
  · rfl
  · change u 1*u 2/reading (atZero u) = u 1
    rw [hr,mul_div_cancel_right₀ _ h.2.1.ne']
  · exact hr
  · change contrast (atZero u) = u 3
    apply exp_injective
    rw [quotient rfl,div_eq_iff (by
      linarith only [(abs_lt.mp (gap_strict (x := atZero u) rfl)).2])]
    linarith only [(parameters h).1,hh,hg,
      congrArg (fun q => q*exp (u 3)) hh,congrArg (fun q => q*exp (u 3)) hg]

end
end Tidal.BandFlux
