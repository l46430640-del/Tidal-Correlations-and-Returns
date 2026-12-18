import Tidal.Cost.Distance

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics Precision Cost
open scoped Matrix Classical Matrix.Norms.Frobenius

variable {M N : Mat} {r e : ℝ}

/-- The displacement to the nearest null matrix is itself null.
This gives an exact affine coordinate for the quadratic trace. -/
theorem normal (h : Tide M) (hs : ‖invariant M‖ < power M) :
    ∃ E : Mat, Tide E ∧ weight E = clearance M ∧
      ∀ t : ℂ, invariant (M - t • E) = (1-t)*invariant M := by
  obtain ⟨V,_,hV,h₀,hw,_,he⟩ := projection h hs
  let E := M - V
  have hn : invariant E = 0 := by
    rw [show E = _ from hw,invariant_smul,adjoint,h₀,star_zero,mul_zero]
  have ht := invariant_sub M E
  rw [show M-E = V from sub_sub_cancel ..,hn,h₀] at ht
  exact ⟨E,h.sub hV,Precision.size ((norm_nonneg _).trans_lt hs) (distance h₀ hw he),fun t => by
    rw [invariant_sub,invariant_smul,hn,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    linear_combination -t*ht⟩

/-- A two-sided estimate valid even at a singular report. -/
theorem mass (M : Mat) :
    2*clearance M*(weight M-clearance M) ≤ ‖invariant M‖ ∧
      ‖invariant M‖ ≤ 2*clearance M*weight M := by
  have hd := clearance_nonneg M
  have hw : 0 ≤ weight M := sqrt_nonneg _
  have hi : ‖invariant M‖^2 + 4 * clearance M^4 = (2*clearance M*weight M)^2 := by
    rw [show clearance M^4 = (clearance M^2)^2 by ring,mul_pow,mul_pow,square,clearance_sq]
    linear_combination slack_sq M
  have hu : ‖invariant M‖ ≤ 2*clearance M*weight M :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith only [hi,pow_nonneg hd 4])
  have hl : 2*clearance M*weight M ≤ ‖invariant M‖+2*clearance M^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [hi,mul_nonneg (norm_nonneg (invariant M)) (sq_nonneg (clearance M))]
  exact ⟨by linarith only [hl],hu⟩

theorem small_clearance (M : Mat) (hp : 0 < weight M) (hc : ‖invariant M‖ ≤ e*weight M^2) :
    clearance M ≤ e*weight M ∧ clearance M*weight M ≤ ‖invariant M‖ := by
  have hh := (bounds (show 0 < power M by rw [← square]; positivity)).2.2.1
  rw [contrast,← square,le_div_iff₀ (by positivity)] at hh
  rw [clearance]
  exact ⟨mul_le_mul_of_nonneg_right ((le_of_mul_le_mul_right
    (hh.trans hc) (by positivity))) hp.le,by rwa [mul_assoc,← sq]⟩

theorem clearance_bound (M : Mat) : clearance M ≤ 3/4*weight M := by
  have hn : 0 ≤ weight M := sqrt_nonneg _
  apply (sq_le_sq₀ (clearance_nonneg _) (by positivity)).mp
  rw [clearance_sq,mul_pow,square]
  linarith only [show 0 ≤ slack M from sqrt_nonneg _,Precision.pos M]

-- Retain the factor 1-r. An additive estimate on the denominator
-- alone loses uniformity as r tends to one.
theorem quadratic {h : ℝ} (hh : 0 ≤ h)
    (hp : 0 < weight M) (hc : ‖invariant M‖ ≤ e*weight M^2) (he : 3*e ≤ h)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : weight (M-N) ≤ r*clearance M) :
    ‖invariant N - invariant M‖ ≤ r*(1+h)*‖invariant M‖ ∧
    (1-r)*max (1/16) (1-h)*‖invariant M‖ ≤ ‖invariant N‖ := by
  have hx := clearance_nonneg M
  obtain ⟨hx₁,hx₂⟩ := small_clearance M hp hc
  have h₁ : weight (M-N) ≤ clearance M := hd.trans (mul_le_of_le_one_left hx hr')
  have h₂ : 3*clearance M ≤ h*weight M := by
    linarith only [hx₁,mul_le_mul_of_nonneg_right he hp.le]
  constructor
  · have ht : (2*weight M+clearance M)*clearance M ≤ (1+h)*‖invariant M‖ := by
      linarith only [(mass M).1,mul_le_mul_of_nonneg_right h₂ hx,
        mul_le_mul_of_nonneg_left hx₂ hh]
    have hq := quadratic_error M (M-N)
    rw [sub_sub_cancel,← square] at hq
    refine hq.trans ?_
    have hn : 0 ≤ weight (M-N) := sqrt_nonneg _
    linarith only [mul_le_mul_of_nonneg_right h₁ hn,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*weight M+clearance M by positivity),
      mul_le_mul_of_nonneg_left ht hr]
  obtain ⟨ha,hb⟩ := abs_le.mp (lipschitz M N)
  have hw : weight M ≤ weight (M-N)+weight N := by
    simp only [Precision.frobenius]
    exact norm_le_norm_sub_add _ _
  have hu : (1-r)*clearance M ≤ clearance N := by linarith only [hd,hb]
  have hv : max (1/16) (1-h)*weight M ≤ weight N-clearance N := by
    rw [max_mul_of_nonneg _ _ hp.le,max_le_iff]
    exact ⟨by linarith only [hw,h₁,clearance_bound M,clearance_bound N],
      by linarith only [hw,h₁,ha,h₂]⟩
  have hp' : 0 < max (1/16) (1-h) := lt_max_of_lt_left (by norm_num)
  have hr'' := sub_nonneg.mpr hr'
  calc
    _ ≤ (1-r)*max (1/16) (1-h)*(2*clearance M*weight M) :=
      mul_le_mul_of_nonneg_left (mass M).2 (by positivity)
    _ = 2*((1-r)*clearance M)*(max (1/16) (1-h)*weight M) := by ring
    _ ≤ 2*clearance N*(weight N-clearance N) := by gcongr; exact mul_nonneg two_pos.le (clearance_nonneg _)
    _ ≤ _ := (mass N).1

end
end Tidal.Guard
