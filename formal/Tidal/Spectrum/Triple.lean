import Tidal.Matrix.Invariant
import Mathlib.Analysis.Complex.Polynomial.Basic

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! Work with an unordered splitting. This avoids choosing analytic
branches through a multiple eigenvalue. -/

variable {I J u v w z : ℂ}

def Root (I J z : ℂ) := z^3-I*z-J = 0

structure Split (I J u v w : ℂ) : Prop where
  sum : u+v+w = 0
  pair : -(u*v+v*w+w*u) = I
  prod : u*v*w = J

open Polynomial in
theorem first (I J : ℂ) : ∃ z, Root I J z := by
  let p := X^3-(C I*X+C J)
  have hd : 0 < p.natDegree := by
    have hh := (natDegree_add_le (C I * X) (C J)).trans
      (max_le_max (natDegree_C_mul_le I X) le_rfl)
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt (hh.trans_lt (by simp)),natDegree_X_pow]
    decide
  obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hd)
  unfold Polynomial.IsRoot at hz
  exact ⟨z,by simpa [Root,p,sub_add_eq_sub_sub] using hz⟩

theorem split (I J : ℂ) : ∃ u v w, Split I J u v w := by
  obtain ⟨u,hu⟩ := first I J
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (4*I-3*u^2) (by decide : 0 < 2)
  refine ⟨u,(-u+d)/2,(-u-d)/2,by ring,?_,?_⟩
  · linear_combination hd/4
  unfold Root at hu
  linear_combination hu-u*hd/4

namespace Split
variable (h : Split I J u v w)
include h

theorem factor (z : ℂ) : z^3-I*z-J = (z-u)*(z-v)*(z-w) := by
  rw [← h.pair,← h.prod]
  linear_combination z^2*h.sum

theorem roots : Root I J z ↔ z = u ∨ z = v ∨ z = w := by
  simp only [Root,h.factor,mul_eq_zero,sub_eq_zero,or_assoc]

theorem left : Root I J u := h.roots.mpr (.inl rfl)
theorem mid : Root I J v := h.roots.mpr (.inr (.inl rfl))
theorem right : Root I J w := h.roots.mpr (.inr (.inr rfl))

theorem square : u^2+v^2+w^2 = 2*I := by
  rw [← h.pair]
  linear_combination (u+v+w)*h.sum

theorem cycle : Split I J v w u := by
  constructor
  · linear_combination h.sum
  · linear_combination h.pair
  linear_combination h.prod

theorem flip : Split I J u w v := by
  constructor
  · linear_combination h.sum
  · linear_combination h.pair
  linear_combination h.prod

end Split

theorem Root.bound (h : Root I J z) : ‖z‖ ≤ 1+‖I‖+‖J‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · linarith [norm_nonneg I,norm_nonneg J]
  have he : z^3 = I*z+J := by unfold Root at h; linear_combination h
  have hh := norm_add_le (I*z) J
  rw [← he,norm_pow,norm_mul] at hh
  have ht : 1 ≤ ‖z‖ := (not_le.mp hz).le
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le ht
  have hs : ‖z‖^2 ≤ ‖I‖+‖J‖ := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh,le_mul_of_one_le_right (norm_nonneg J) ht]
  linarith only [hs,le_mul_of_one_le_right hp.le ht,sq ‖z‖]

end
end Tidal.Spectral
