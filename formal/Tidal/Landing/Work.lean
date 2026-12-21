import Tidal.Pulse.Arc

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {o : Orbit} {a : Train} {i : ℕ} {t u x y C r κ σ : ℝ}

theorem energy_le (ht : o.a ≤ t) (hu : t ≤ u) : o.e u ≤ o.e t :=
  decreases hu fun y hy => ⟨_,o.de (ht.trans hy.1),by
    have := o.npos (ht.trans hy.1)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)⟩

theorem force (hs : σ = 1 ∨ σ = -1) (x : ℝ) :
    2*σ*sinh x*cosh x ≤ 2*sinh x^2 + 1 := by
  rcases hs with rfl|rfl
  · linarith only [cosh_sq_sub_sinh_sq x,sq_nonneg (cosh x - sinh x)]
  · linarith only [cosh_sq_sub_sinh_sq x,sq_nonneg (cosh x + sinh x)]

/-- Exact comparison for an arbitrary time interval. Adding R²/2 to
the energy absorbs the difference of hyperbolic sine and cosine. -/
theorem work (ht : o.a ≤ t) (hu : t ≤ u) (hs : σ = 1 ∨ σ = -1) :
    o.e u + o.R u ^ 2/2 - (o.e t + o.R t ^ 2/2) ≤
      2*o.n u*(σ*o.p u) - 2*o.n u*(σ*o.p t) := by
  refine deriv_compare (f := fun x => o.e x + o.R x^2/2)
    (g := fun x => 2*o.n u*(σ*o.p x)) hu ?_
  intro y hy
  have hh := ht.trans hy.1
  have h := o.flow y hh
  refine ⟨_,_,(o.de hh).add ((h.hR.pow 2).div_const 2),
    (h.hp.const_mul σ).const_mul _,?_⟩
  have hv := mul_le_mul_of_nonneg_left (force hs (o.s y))
    (mul_nonneg (o.npos (ht.trans hu)).le (sq_nonneg (o.R y)))
  have hn := mul_le_mul_of_nonneg_right (o.n_le hh hy.2)
    (show 0 ≤ 2*o.j y^2 + o.R y^2 by positivity)
  unfold Orbit.j at *
  linarith only [hv,hn]

theorem energy_zero (a : Train) (i : ℕ) : a.o.e (a.z i) = a.v i ^ 2 := by
  simp [Orbit.e,Orbit.j,Train.v,(a.chain i).left]

theorem root (a : Train) (i : ℕ) : a.v i * a.r i < 2*a.o.n (a.z i) := by
  let n := a.o.n (a.z i)
  have hh := a.o.constraint (a.starts i)
  rw [energy_zero] at hh
  obtain ⟨hr,hl,he⟩ := phase_eq (a.vpos i) (a.vlt i)
  change 2*a.H i*a.r i = a.v i*(1+a.r i^2) at he
  change 4*n*(a.H i-n) = a.v i^2 + _ at hh
  have hm : (2*n-a.v i*a.r i)*(a.v i-2*n*a.r i) = a.o.φ (a.z i)*a.r i := by
    linear_combination a.r i * hh - 2*n * he
  change 0 < a.r i at hr
  change a.r i < 1 at hl
  have hp := mul_pos (a.o.φpos (a.starts i)) hr
  rw [← hm] at hp
  rcases mul_pos_iff.mp hp with hp|hp
  · exact sub_pos.mp hp.1
  have hn : 0 < n := a.o.npos (a.starts i)
  linarith only [hp,mul_lt_mul_of_pos_left hl hn,mul_lt_mul_of_pos_left hl (a.vpos i)]

end
end Tidal.Landing
