import Tidal.Stability.Principle
import Tidal.Exposure.Total

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Barrier
noncomputable section
open scoped NNReal

open Stability Real
variable {ι : Type} [Fintype ι] {D : Point → ι → ℝ}
  {A B P r t e : ℝ} {L g k : ℝ → ℝ}

theorem weighted (hp : 0 < P) (he : 0 ≤ e)
    (hc : ∀ p : Point, p.1 ∈ Icc A B → ContinuousAt D p)
    (hm : ∀ s ∈ Icc A B, Function.Periodic (fun y => D (s,y)) P)
    (ha : g A = 0)
    (hg : ∀ u ∈ Icc A B, HasDerivAt g (k u) u)
    (hk : ∀ u ∈ Icc A B, L u < k u)
    (hpos : ∀ u ∈ Icc A B, 0 < k u)
    (hi : ∀ y ∈ Icc 0 P, ‖D (A,y)‖ ≤ e)
    (hd : ∀ p ∈ slab A B P, ‖D p‖ ≤ r → Bound D (L p.1) p.1 p.2)
    (ht : t ∈ Icc A B) (x : ℝ) :
    min ‖D (t,x)‖ r ≤ e*exp (g t) := by
  let w (s : ℝ) := exp (g s)
  let F (p : Point) := min ‖D p‖ r / w p.1
  have hpos' (s : ℝ) : 0 < w s := exp_pos _
  have hc' : ContinuousOn F (slab A B P) := fun p hp =>
    by
      have hu := hc p hp.1
      have hv : ContinuousAt w p.1 := (hg _ hp.1).continuousAt.rexp
      apply ContinuousAt.continuousWithinAt
      unfold F
      fun_prop (disch := exact (hpos' _).ne')
  obtain ⟨⟨u,y⟩,⟨hu,hy⟩,hmax⟩ := (compact A B P).exists_isMaxOn
    ⟨(t,0),ht,left_mem_Icc.mpr hp.le⟩ hc'
  change u ∈ Icc A B at hu
  let m := F (u,y)
  have hall (s) (hs : s ∈ Icc A B) (z : ℝ) :
      min ‖D (s,z)‖ r ≤ m*w s := by
    obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hp z 0
    rw [zero_add] at hi
    apply (div_le_iff₀ (hpos' s)).mp
    rw [← show D (s,z-i • P) = D (s,z) from (hm s hs).sub_zsmul_eq i]
    exact hmax (show (s,z-i • P) ∈ slab A B P from ⟨hs,Ico_subset_Icc_self hi⟩)
  apply (hall _ ht x).trans
  apply mul_le_mul_of_nonneg_right _ (hpos' _).le
  by_contra! h
  have hmp := he.trans_lt h
  have hh : min ‖D (u,y)‖ r = m*w u :=
    (div_mul_cancel₀ _ (hpos' u).ne').symm
  rcases hu.1.eq_or_lt with h0|h0
  · have ha : w A = 1 := by simp [w,ha]
    rw [← h0,ha,mul_one] at hh
    exact h.not_ge (hh.ge.trans ((min_le_left ..).trans (hi y hy)))
  have hdw : HasDerivAt (fun s => m*w s) (k u*(m*w u)) u := by
    apply ((hg u hu).exp.const_mul m).congr_deriv
    unfold w
    ring
  apply (mul_pos hmp (hpos' u)).not_ge
  apply contact (hk _ hu) hdw _ _ hh (hd (u,y) ⟨hu,hy⟩)
  · exact (hc (u,y) hu).norm.comp (f := fun s => (s,y)) (by fun_prop)
  filter_upwards [Ioo_mem_nhdsLT h0] with s hs
  refine ⟨?_,hall _ ⟨hs.1.le,hs.2.le.trans hu.2⟩⟩
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (show w s < w u from ?_) hmp)
    (hh.ge.trans (min_le_right ..))
  apply exp_lt_exp.mpr
  exact strictMonoOn_of_deriv_pos (convex_Icc A B) (fun z hz =>
    (hg z hz).continuousAt.continuousWithinAt) (fun z hz => by
      rw [(hg z (interior_subset hz)).deriv]; exact hpos _ (interior_subset hz))
    ⟨hs.1.le,hs.2.le.trans hu.2⟩ hu hs.2

end
end Tidal.Barrier
