import Tidal.Rigidity.Derivatives

open Set Filter Topology Real
namespace Tidal.Rigidity
noncomputable section
open scoped Classical

/-! The ideal of functions vanishing near a point is preserved
by directional derivatives. A finite list of generators hence
satisfies a homogeneous linear system along each line segment.
Gronwall propagates the common zero. -/

variable {U : Set Base} {A : Collection} {f g : FieldOn} {x y : Base}
variable {n : ℕ} {r : Fin n → A}

def vector (x y : Base) (r : Fin n → A) (t : ℝ) (i : Fin n) :=
  (r i).val (line x y t)

theorem span_bound (h : Stable U A) (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    {f : A} (hf : f ∈ Submodule.span A (range r)) :
    ∃ K ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ‖f.val (line x y t)‖ ≤ K*‖vector x y r t‖ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      exact ⟨1,zero_le_one,fun t _ => by rw [one_mul]; exact norm_le_pi_norm (vector x y r t) i⟩
  | zero =>
      refine ⟨0,le_rfl,fun _ _ => ?_⟩
      change ‖(0:ℝ)‖ ≤ _
      simp
  | add f g _ _ h₁ h₂ =>
      obtain ⟨K,hK,hk⟩ := h₁
      obtain ⟨L,hL,hl⟩ := h₂
      refine ⟨K+L,add_nonneg hK hL,?_⟩
      intro t ht
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hk t ht) (hl t ht))
  | smul a f _ h₁ =>
      obtain ⟨K,hK,hk⟩ := h₁
      obtain ⟨L,hl⟩ := isCompact_Icc.exists_bound_of_continuousOn (along h hu hx hy a)
      refine ⟨|L| * K,mul_nonneg (abs_nonneg _) hK,?_⟩
      intro t ht
      change ‖a.val (line x y t)*f.val (line x y t)‖ ≤ _
      rw [norm_mul,mul_assoc]
      exact mul_le_mul ((hl t ht).trans (le_abs_self _)) (hk _ ht) (norm_nonneg _) (abs_nonneg _)

theorem all_zero {v v' : ℝ → Fin n → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (v' t) t) (h0 : v 0 = 0)
    (hb : ∀ i, ∃ K ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ‖v' t i‖ ≤ K*‖v t‖) : v 1 = 0 := by
  choose K hk he using hb
  let L := ∑ i, K i
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => hk _
  have hc : ContinuousOn v (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (K := L) (ε := 0)
    hc (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (δ := 0) (by simp [h0]) (by
      intro t ht
      rw [add_zero,pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact (he i t (Ico_subset_Icc_self ht)).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := K) (fun j _ => hk j)
          (Finset.mem_univ i)) (norm_nonneg _))) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [gronwallBound_ε0_δ0] using hh

theorem propagate (h : Stable U A) (fg : A.FG) (ho : IsOpen U) (hu : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) (hf : f ∈ A) (hz : ∀ᶠ z in 𝓝 x, f z = 0) : f y = 0 := by
  let := isNoetherianRing_of_fg fg
  obtain ⟨n,r,hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (vanishing A x))
  have h0 (i) : r i ∈ vanishing A x := by rw [← hr]; exact Submodule.subset_span (mem_range_self i)
  choose d hd hd' using fun i => derivative h ho hu hx hy (h0 i)
  have h1 : vector x y r 1 = 0 := by
    refine all_zero (v' := vector x y d) ?_ ?_ ?_
    · exact fun t ht => hasDerivAt_pi.mpr (fun i => hd' i _ ht)
    · funext i
      have he : ∀ᶠ z in 𝓝 x, (r i).val z = 0 := h0 i
      simpa only [vector,start,Pi.zero_apply] using he.self_of_nhds
    intro i
    exact span_bound h hu hx hy (r := r) (f := d i) (by rw [hr]; exact hd i)
  obtain ⟨K,_,hk⟩ := span_bound h hu hx hy (r := r) (f := ⟨f,hf⟩) (by rw [hr]; exact hz)
  simpa [h1] using
    hk 1 (right_mem_Icc.mpr zero_le_one)

end
end Tidal.Rigidity
