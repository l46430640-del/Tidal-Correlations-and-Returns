import Tidal.Quadrature.Slice
import Tidal.Moor.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn
open scoped ContDiff ENat
variable {A B H t u s x : ℝ} {k j : ℕ} {o : Orbit}
  {T W : ℝ → ℝ} {F G : Scalar}

theorem scalar (hu : A ≤ u)
    (hi : |T A| ≤ H) (hd : ∀ y ∈ Icc A u, ∃ a b, HasDerivAt T a y ∧
      HasDerivAt W b y ∧ |a| ≤ -b*B) :
    |T u| ≤ H + (W A-W u)*B := by
  have he : ∀ y ∈ Icc A u, ∃ a b, HasDerivAt T a y ∧
      HasDerivAt (fun r => (-W r)*B) b y ∧ |a| ≤ b := by
    intro y hy; obtain ⟨a,b,ha,hb,hc⟩ := hd y hy
    exact ⟨a,-b*B,ha,hb.fun_neg.mul_const _,hc⟩
  have h₁ := deriv_compare (f := T) (g := fun y => (-W y)*B) hu fun y hy => by
    obtain ⟨a,b,ha,hb,hc⟩ := he y hy
    exact ⟨a,b,ha,hb,(le_abs_self _).trans hc⟩
  have h₂ := deriv_compare (f := fun y => -T y) (g := fun y => (-W y)*B) hu fun y hy => by
    obtain ⟨a,b,ha,hb,hc⟩ := he y hy
    exact ⟨-a,b,ha.fun_neg,hb,(neg_le_abs _).trans hc⟩
  rw [abs_le]; rw [abs_le] at hi; constructor <;> linarith

theorem partial_time (hf : ContDiff ℝ ∞ F) {a : ℝ}
    (hd : ∀ x, HasDerivAt (fun r => F (r,x)) (a*G (s,x)) s) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun r => jet 1 j (cut F r) x) (a*jet 1 j (cut G s) x) s := by
  have he : cut (rad F) s = (fun x => a*cut G s x) := by
    funext y
    exact (radial (hf.differentiable (by simp) (s,y))).unique (hd y)
  have ht := radial ((part_smooth hf j).differentiable (by simp) (s,x))
  unfold rad at ht
  rw [commute hf] at ht
  simp only [one]
  apply ht.congr_deriv
  change iteratedDeriv j (cut (rad F) s) x = _
  rw [he,iteratedDeriv_const_mul_field]

theorem integrate (hf : ContDiff ℝ ∞ F) (hA : o.a ≤ t)
    (hi : Control 1 k x (cut F (Barrier.start o t)) H)
    (hd : ∀ s x, HasDerivAt (fun u => F (u,x)) (Barrier.rate o s*G (s,x)) s)
    (hg : ∀ s ∈ Icc (Barrier.start o t) 0, Control 1 k x (cut G s) B)
    (hs : s ∈ Icc (Barrier.start o t) 0) :
    Control 1 k x (cut F s) (H+(o.T t-o.T o.a)*B) := by
  refine ⟨(cut_smooth hf s).contDiffAt,fun j hj => ?_⟩
  have hb := (hg _ hs).nonneg
  have hu := Barrier.active o s
  apply le_trans (scalar (W := Barrier.clock o 0) (T := fun r => jet 1 j (cut F r) x)
    (B := B) hs.1 (hi.bounds j hj) ?_)
  · simp only [Barrier.clock,Barrier.initial hA,Landing.clock,add_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (o.T_le le_rfl hu) _) hb) _
  intro y hy
  have hh := (hg y ⟨hy.1,hy.2.trans hs.2⟩).bounds j hj
  refine ⟨_,_,partial_time hf (hd y) j x,Barrier.dclock o 0 y,?_⟩
  rw [abs_mul,abs_of_nonpos (Barrier.negative o (hy.2.trans hs.2))]
  exact mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr (Barrier.negative o (hy.2.trans hs.2)))

end
end Tidal.Recover
