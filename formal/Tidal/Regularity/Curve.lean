import Tidal.Regularity.Order

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f g u : Point → Vec ι} {n k : ℕ}
  {A B t P e b C x : ℝ}
variable {d : ℝ → Vec ι} {L ε : ℝ}

/-- Clipping the distance between trajectories lets us work in
a fixed compact neighborhood of the reference curve. -/
theorem bounded (ht : A ≤ B) (hL : 0 ≤ L) (he : 0 ≤ e) (hi : ‖d A‖ ≤ e)
    (hc : ∀ s ∈ Icc A B, ContinuousAt d s)
    (hd : ∀ s ∈ Icc A B, e ≤ ‖d s‖ → ‖d s‖ ≤ 1 →
      ∃ v, HasDerivAt d v s ∧ ‖v‖ ≤ L*‖d s‖) :
    min ‖d B‖ 1 ≤ e*exp ((L+1)*(B-A)) := by
  let w (s : ℝ) := exp ((L+1)*(s-A))
  let F (s : ℝ) := min ‖d s‖ 1/w s
  have hp (s) : 0 < w s := exp_pos _
  have hcont : ContinuousOn F (Icc A B) := by
    have hh : ContinuousOn d (Icc A B) := fun _ hs => (hc _ hs).continuousWithinAt
    exact (hh.norm.inf continuousOn_const).div (by unfold w; fun_prop) (fun s _ => (hp s).ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨B,right_mem_Icc.mpr ht⟩ hcont
  let m := F u
  have h (s : ℝ) (hs : s ∈ Icc A B) : min ‖d s‖ 1 ≤ m*w s :=
    (div_le_iff₀ (hp s)).mp (hm hs)
  apply (h _ (right_mem_Icc.mpr ht)).trans
  apply mul_le_mul_of_nonneg_right _ (hp _).le
  by_contra! hh
  have hmp := he.trans_lt hh
  have hf : min ‖d u‖ 1 = m*w u := (div_mul_cancel₀ _ (hp _).ne').symm
  rcases hu.1.eq_or_lt with h₀|h₀
  · rw [← h₀,show w A = 1 by simp [w],mul_one] at hf
    exact hh.not_ge (hf.ge.trans ((min_le_left ..).trans hi))
  have hw : 1 ≤ w u := one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hu.1))
  have h₁ : e ≤ ‖d u‖ := hh.le.trans ((le_mul_of_one_le_right hmp.le hw).trans
    (hf.ge.trans (min_le_left ..)))
  have hg : HasDerivAt (fun s => m*w s) ((L+1)*(m*w u)) u := by
    apply (((((hasDerivAt_id' u).sub_const A).const_mul (L+1)).exp).const_mul m).congr_deriv
    unfold w; ring
  apply (mul_pos hmp (hp u)).not_ge
  apply contact (D := fun p => d p.1) (x := 0) (lt_add_one L) hg (hc u hu).norm _ hf
  · intro h₂ i
    obtain ⟨v,hv,hb⟩ := hd u hu h₁ h₂
    exact ⟨fun _ => 0,_,rfl,hasDerivAt_pi.mp hv i,(norm_le_pi_norm v i).trans hb⟩
  filter_upwards [Ioo_mem_nhdsLT h₀] with s hs
  refine ⟨?_,fun _ => h _ ⟨hs.1.le,hs.2.le.trans hu.2⟩⟩
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left _ hmp) (hf.ge.trans (min_le_right ..))
  exact exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hs.2 A) (by positivity))

theorem tolerance_curve (A B : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ e > (0:ℝ), ∀ d : ℝ → Vec ι, ‖d A‖ ≤ e →
      (∀ s ∈ Icc A B, ContinuousAt d s) →
      (∀ s ∈ Icc A B, e ≤ ‖d s‖ → ‖d s‖ ≤ 1 →
        ∃ v, HasDerivAt d v s ∧ ‖v‖ ≤ L*‖d s‖) →
      ∀ t ∈ Icc A B, ‖d t‖ < ε := by
  obtain ⟨e,he,h⟩ := exists_between (show (0:ℝ)< min 1 ε/exp ((L+1)*(B-A)) by positivity)
  rw [lt_div_iff₀ (exp_pos _)] at h
  refine ⟨e,he,fun d hi hc hd t ht => ?_⟩
  have hu : Icc A t ⊆ Icc A B := Icc_subset_Icc_right ht.2
  have hm := (bounded ht.1 hL he.le hi (fun _ hs => hc _ (hu hs))
    (fun s hs => hd s (hu hs))).trans_lt
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ht.2 A) (by positivity))) he.le).trans_lt h)
  exact (min_lt_iff.mp hm).resolve_right (not_lt_of_ge (min_le_left ..)) |>.trans_le (min_le_right ..)

end
end Tidal.Regularity
