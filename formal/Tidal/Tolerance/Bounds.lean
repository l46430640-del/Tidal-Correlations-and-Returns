import Tidal.Tolerance.Spread

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tolerance
noncomputable section
open scoped NNReal

open Real Turn Tides Optics Letter
open scoped Classical Matrix
variable {M N : Mat} {s m l x y z q F P d : ℝ}

theorem sizes (h : Dial.q M ∈ Ioo (1:ℝ) 2) :
    0 < Dial.total M ∧ 0 < power M ∧
    (Dial.q M-1)/2*Dial.total M ≤ Precision.radius M * power M ∧
    Precision.radius M * power M ≤ 2*(Dial.q M-1)*Dial.total M ∧
    Precision.radius M ≤ 2*(Dial.q M-1) := by
  obtain ⟨hs,he⟩ := circle h.1
  have hq := zero_lt_one.trans h.1
  have hp := (mul_pos hs (add_pos hq one_pos)).trans_le (energy h)
  have ht : 0 < Dial.total M := by rw [Dial.total,he]; positivity
  have hh := Precision.bounds hp
  have h₁ := (div_le_iff₀ hp).mp (show ‖Precision.invariant M‖/power M ≤ 2*Precision.radius M by
    change Precision.contrast M ≤ _
    linarith only [hh.2.1])
  have h₂ := ((le_div_iff₀ hp).mp hh.2.2.1).trans (spread h.1).2
  have hg := (spread h.1).1
  have hf := sub_pos.mpr h.1
  rw [he] at h₂ hg
  refine ⟨ht,hp,?_,?_,?_⟩
  · rw [Dial.total,he]
    have hj : 3/5*(1+Dial.q M^2) ≤ Dial.q M+1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h.2.le) (by positivity : 0 ≤ 3*Dial.q M+1)]
    linarith only [h₁,hg,mul_le_mul_of_nonneg_left hj (mul_pos hs hf).le]
  · rw [Dial.total,he]
    linarith only [h₂,mul_nonneg (mul_pos hs hq).le (sq_nonneg (Dial.q M-1))]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₂,mul_le_mul_of_nonneg_left (energy h) hf.le]

theorem reading (h : Dial.q M ∈ Ioo (1:ℝ) 2) :
    let d := Precision.radius M
    (Dial.q M-1)/2 ≤ d*power M/Dial.total M ∧
    d*power M/Dial.total M ≤ 2*(Dial.q M-1) ∧ d ≤ 2*(Dial.q M-1) ∧
    (¬Dial.fast M → (Dial.q M-1)/4 < d) := by
  obtain ⟨ht,_,hl,hu,hb⟩ := sizes h
  refine ⟨(le_div_iff₀ ht).mpr hl,(div_le_iff₀ ht).mpr hu,hb,fun hn => ?_⟩
  have he : power M < 2*Dial.total M := lt_of_not_ge hn
  apply lt_of_mul_lt_mul_right _ ht.le
  have hr := mul_pos (sub_pos.mpr h.1) ht
  have hd := mul_lt_mul_of_pos_right he (pos_of_mul_pos_left
    ((show 0 < (Dial.q M-1)/2*Dial.total M by linarith only [hr]).trans_le hl) (Precision.pos _))
  linarith only [hl,hd]

end
end Tidal.Tolerance
