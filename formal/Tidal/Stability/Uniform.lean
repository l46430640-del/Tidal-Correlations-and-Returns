import Tidal.Stability.Orders

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! The second pass needs no clipping. The reference gradients
are now uniformly bounded on compact parameter intervals. -/

variable {ι : Type} [Fintype ι] {A P B : ℝ} {J : Set ℝ}
  {E : System ι} {f : ℝ → Point → Vec ι}

def Uniform (f : ℝ → Point → Vec ι) :=
  ∀ J : Set ℝ, IsCompact J → ∀ B : ℝ, ∃ K > (0:ℝ),
    ∀ r ∈ J, ∀ s ∈ J, ∀ t, |t| ≤ B → ∀ x, ‖f s (t,x)-f r (t,x)‖ ≤ K*|s-r|

variable (h : Family E A P f)
include h

theorem Family.tangent (hJ : IsCompact J) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ J, ∀ s ∈ J, ∀ p ∈ slab A B P, Bound (f s-f r) L p.1 p.2 := by
  have hd : Continuous (fun p : ℝ × Point => X (f p.1) p.2) := (h.orders [(0,1)]).2
  let a (u : (ℝ × ℝ) × Point) := (data (f u.1.2) u.2,X (f u.1.1) u.2)
  have ha : Continuous a := (continuous_snd.fst.prodMk
    (h.joint.comp (continuous_fst.snd.prodMk continuous_snd))).prodMk
    (hd.comp (continuous_fst.fst.prodMk continuous_snd))
  have hs := ((hJ.prod hJ).prod (compact A B P)).image ha
  obtain ⟨L,hL⟩ := (smooth_source E).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  refine ⟨L,L.coe_nonneg,fun r hr s hs p hp => Stability.tangent (h.solve r) (h.solve s) ?_⟩
  have hu := hL.norm_sub_le (mem_image_of_mem a (mk_mem_prod (mk_mem_prod hr hs) hp))
    (mem_image_of_mem a (mk_mem_prod (mk_mem_prod hr hr) hp))
  simpa only [a,show ‖a ((r,s),p)-a ((r,r),p)‖ = ‖(f s-f r) p‖ by
    simp [a,data,Prod.norm_def]] using hu

theorem Family.forward (hJ : IsCompact J) (B : ℝ) :
    ∃ K > (0:ℝ), ∀ r ∈ J, ∀ s ∈ J, ∀ t ∈ Icc A B, ∀ x, ‖f s (t,x)-f r (t,x)‖ ≤ K*|s-r| := by
  obtain ⟨L,hL,hb⟩ := h.tangent hJ B
  obtain ⟨k,hk⟩ := exists_gt L
  have hk' := hL.trans_lt hk
  obtain ⟨C,hC⟩ := (h.start.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hJ.prod (isCompact_Icc (a := (0:ℝ)) (b := P)))
  refine ⟨((C:ℝ)+1)*exp (k*(B-A)),by positivity,fun r hr s hs t ht x => ?_⟩
  have hi (y : ℝ) (hy : y ∈ Icc 0 P) : ‖(f s-f r) (A,y)‖ ≤ ((C:ℝ)+1)*|s-r| := by
    have hu := hC.norm_sub_le (mk_mem_prod hs hy) (mk_mem_prod hr hy)
    simp [slice,Prod.norm_def,Real.norm_eq_abs] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have he := principle (D := f s-f r) (r := ‖(f s-f r) (t,x)‖) h.pos hk' hk
    (mul_nonneg (by positivity) (abs_nonneg _))
    ((h.solve s).smooth.continuous.sub (h.solve r).smooth.continuous)
    (fun u => ((h.solve s).period u).sub ((h.solve r).period u)) hi
    (fun p hp _ => hb _ hr _ hs p hp) ht x
  rw [min_self] at he
  rw [mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hk'.le)) (by positivity))

theorem Family.reversed : Family (reflect E) (-A) P (fun r => rev (f r)) := by
  refine ⟨h.pos,fun r => reverse (h.solve r),?_⟩
  unfold slice rev
  simp only [neg_neg]
  exact h.start

theorem Family.uniform : Uniform f := by
  intro J hJ B
  obtain ⟨K,hK,hl⟩ := h.forward hJ B
  obtain ⟨M,_,hu⟩ := h.reversed.forward hJ B
  refine ⟨max K M,lt_max_of_lt_left hK,fun r hr s hs t ht x => ?_⟩
  rcases le_total A t with ha|ha
  · exact (hl r hr s hs t ⟨ha,(le_abs_self _).trans ht⟩ x).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
  have he := hu r hr s hs (-t) ⟨neg_le_neg ha,(neg_le_abs _).trans ht⟩ x
  simp only [rev,neg_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

theorem Family.derivatives (vs : List Point) : Uniform (fun r => iter (f r) vs) := by
  induction vs generalizing ι with
  | nil => exact h.uniform
  | cons v vs ih =>
    intro J hJ B
    obtain ⟨K,hK,hb⟩ := ih (h.extend v) J hJ B
    refine ⟨K,hK,fun r hr s hs t ht x => ?_⟩
    dsimp only
    rw [reduce,reduce]
    exact (projection ..).trans (hb r hr s hs t ht x)

end
end Tidal.Stability
