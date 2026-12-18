import Tidal.Stability.Contact

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! A uniform comparison on a periodic slab, with an arbitrary
size of perturbation. The estimate is local in state space only. -/

def slab (A B P : ℝ) := Icc A B ×ˢ Icc 0 P

theorem compact (A B P : ℝ) : IsCompact (slab A B P) := isCompact_Icc.prod isCompact_Icc

variable {ι : Type} [Fintype ι] {D : Point → ι → ℝ}
  {A B P L r k t e : ℝ}

theorem principle (hp : 0 < P) (hk : 0 < k) (hl : L < k) (he : 0 ≤ e)
    (hc : Continuous D) (hm : ∀ s, Function.Periodic (fun y => D (s,y)) P)
    (hi : ∀ y ∈ Icc 0 P, ‖D (A,y)‖ ≤ e)
    (hd : ∀ p ∈ slab A B P, ‖D p‖ ≤ r → Bound D L p.1 p.2)
    (ht : t ∈ Icc A B) (x : ℝ) :
    min ‖D (t,x)‖ r ≤ e*exp (k*(t-A)) := by
  let w (s : ℝ) := exp (k*(s-A))
  let F (p : Point) := min ‖D p‖ r / w p.1
  have hpos (s : ℝ) : 0 < w s := exp_pos _
  have hc' : Continuous F := (hc.norm.min continuous_const).div
    (by unfold w; fun_prop) (fun _ => (hpos _).ne')
  obtain ⟨⟨u,y⟩,⟨hu,hy⟩,hmax⟩ := (compact A B P).exists_isMaxOn
    ⟨(t,0),ht,left_mem_Icc.mpr hp.le⟩ hc'.continuousOn
  change u ∈ Icc A B at hu
  let m := F (u,y)
  have hall (s) (hs : s ∈ Icc A B) (z : ℝ) :
      min ‖D (s,z)‖ r ≤ m*w s := by
    obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hp z 0
    rw [zero_add] at hi
    apply (div_le_iff₀ (hpos s)).mp
    rw [← show D (s,z-i • P) = D (s,z) from (hm s).sub_zsmul_eq i]
    exact hmax (show (s,z-i • P) ∈ slab A B P from ⟨hs,Ico_subset_Icc_self hi⟩)
  apply (hall _ ht x).trans
  apply mul_le_mul_of_nonneg_right _ (hpos _).le
  by_contra! h
  have hmp := he.trans_lt h
  have hh : min ‖D (u,y)‖ r = m*w u :=
    (div_mul_cancel₀ _ (hpos u).ne').symm
  rcases hu.1.eq_or_lt with h0|h0
  · have ha : w A = 1 := by simp [w]
    rw [← h0,ha,mul_one] at hh
    exact h.not_ge (hh.ge.trans ((min_le_left ..).trans (hi y hy)))
  have hg : HasDerivAt (fun s => m*w s) (k*(m*w u)) u := by
    convert! ((((hasDerivAt_id' u).sub_const A).const_mul k).exp.const_mul m) using 1
    unfold w
    ring
  apply (mul_pos hmp (hpos u)).not_ge
  apply contact hl hg _ _ hh (hd (u,y) ⟨hu,hy⟩)
  · exact (hc.norm.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [Ioo_mem_nhdsLT h0] with s hs
  refine ⟨?_,hall _ ⟨hs.1.le,hs.2.le.trans hu.2⟩⟩
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (show w s < w u from ?_) hmp)
    (hh.ge.trans (min_le_right ..))
  exact exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hs.2 A) hk)

end
end Tidal.Stability
