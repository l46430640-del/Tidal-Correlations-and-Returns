import Tidal.Surge.Return
import Tidal.Pulse.Carry

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Pulse

theorem oriented_speed (ht : t ∈ arc a i) : dir a i*a.o.p t = |a.o.p t| := by
  rw [← abs_of_nonneg (speed ht),abs_mul]
  rcases (orientation a i).1 with hd|hd <;> simp [hd]

theorem energy_change (ht : t ∈ arc a i) :
    2*|a.o.h t-a.H i| ≤ a.v i-|a.o.p t| := by
  rw [Train.H]
  have hm (k : ℕ) : MonotoneOn (flowG a.o (dir a k)) (leg a k) :=
    increasing fun _ hx => ⟨_,(transported_at hx).hg,(transported_at hx).gpos⟩
  have he := oriented_speed ht
  rcases le_total (a.z i) t with ho|ho
  · have hh := hm i (left_mem_Icc.mpr (a.chain i).ordered.le)
      ⟨ho,(arc_slot ht).2⟩ ho
    rw [abs_of_nonpos (sub_nonpos.mpr (a.o.h_le (a.starts i) ho))]
    simp only [flowG,(orientation a i).2.1,he] at hh ⊢
    linarith only [hh]
  rw [abs_of_nonneg (sub_nonneg.mpr (a.o.h_le (active ht) ho))]
  cases i with
  | zero =>
    have hz : a.z 0 ≤ t := by simpa [arc,beginAt] using ht.1
    rw [ho.antisymm hz,Train.v]; simp
  | succ k =>
    have hh := hm k ⟨(arc_slot ht).1,ho⟩ (right_mem_Icc.mpr (a.chain k).ordered.le) ho
    rw [Pulse.flip,neg_mul] at he
    simp only [flowG,(orientation a k).2.2] at hh ⊢
    linarith only [hh,he]

theorem speed_upper (ht : t ∈ arc a i) : |a.o.p t| ≤ a.v i := by
  linarith only [abs_nonneg (a.o.h t-a.H i),energy_change ht]

/-- The derivative of the wave energy is the derivative of R²
multiplied by sinh²(s). Its largest multiplier on this interval is
the one at the observer, giving an endpoint estimate. -/
theorem outward (ht : t ∈ arc a i) (ho : a.z i ≤ t) :
    a.v i^2-a.o.p t^2 ≤ a.o.R (a.z i)^2*sinh (a.o.s t)^2 := by
  let g := sinh (a.o.s t)^2
  have hd := deriv_compare (f := fun u => a.o.R u^2*g) (g := a.o.e) ho fun u hu => by
    have h₀ := (a.starts i).trans hu.1
    have he : sinh (a.o.s u)^2 ≤ g := by
      rw [← sq_abs,abs_sinh,show g = (sinh |a.o.s t|)^2 from by rw [← abs_sinh,sq_abs]]
      exact pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg _))
        (sinh_le_sinh.mpr (inner ht (uIcc_of_le ho ▸ hu)).2) _
    refine ⟨_,_,((a.o.flow u h₀).hR.pow 2).mul_const g,a.o.de h₀,?_⟩
    have hn := a.o.npos h₀
    unfold Orbit.j
    norm_num
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.o.n u*a.o.R u^2)]
  rw [height,Orbit.e,Orbit.j] at hd
  unfold g at hd
  linarith only [hd]

theorem speed_change (ht : t ∈ arc a i) (hd : 0 < d)
    (h₀ : d ≤ a.o.amp (min (a.z i) t)) :
    d*(a.v i^2-a.o.p t^2) ≤ a.v i^2*sinh (a.o.s t)^2 := by
  rcases le_total (a.z i) t with ho|ho
  · rw [min_eq_left ho,Orbit.amp,height,le_div_iff₀ (sq_pos_of_pos (a.o.rpos (a.starts i)))] at h₀
    refine (mul_le_mul_of_nonneg_left (outward ht ho) hd.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)
  have he := drops (active ht) ho
  rw [height] at he
  rw [min_eq_right ho,Orbit.amp,le_div_iff₀ (sq_pos_of_pos (a.o.rpos (active ht)))] at h₀
  by_cases h : d ≤ sinh (a.o.s t)^2
  · linarith only [mul_nonneg hd.le (sq_nonneg (a.o.p t)),
      mul_le_mul_of_nonneg_left h (sq_nonneg (a.v i))]
  have hh := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (le_of_not_ge h))
  rw [Orbit.e,Orbit.j] at hh h₀
  linarith only [hh,mul_le_mul_of_nonneg_right h₀ (sq_nonneg (sinh (a.o.s t)))]

end
end Tidal.Surge
