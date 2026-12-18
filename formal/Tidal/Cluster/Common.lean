import Tidal.Cluster.Steps
import Tidal.Scale.Similarity

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {q : ℕ} {d U A σ l : ℝ} {f : ℝ → ℝ}
  {E Y X : Set ℝ} {D : Fin (q+1) → Set ℝ}

def shared (U l : ℝ) (f : ℝ → ℝ) (D : Fin (q+1) → Set ℝ) (Y X : Set ℝ) :=
  {ε ∈ Ioo (0:ℝ) (2*U) | (∀ j, ε ∈ D j) ∧ f (l+ε) ∈ Y ∧ f (l+ε) ∉ X}

/-- The chart can have holes. Charge the coarse extension constant only
on missing steps and the actual secant bound on all accepted steps. -/
theorem shared_steps {r K Z : ℝ} (h : Scale.Supply A σ l E (D 0) f)
    (hd : 0 < d) (hu : 0 < U) (hm : ∀ j, Abundant (D j) q d (2*U))
    (ht : ∀ y ∈ Y, σ*(y-f l) ∈ Ioc 0 U)
    (hy : ENNReal.ofReal Z ≤ volume Y)
    (hx : volume (Y ∩ X) ≤ ENNReal.ofReal (10752*d*U))
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hz : 10752*d*U+(K*r+6*(d*U)) < Z)
    (hk : ∀ x ∈ D 0, f (l+x) ∈ Y → ∀ y ∈ D 0, f (l+y) ∈ Y →
      |f (l+x)-f (l+y)| ≤ K*|x-y|) :
    ENNReal.ofReal r ≤ volume (shared U l f D Y X) := by
  obtain ⟨F,hF,hL,h₀,hv,hs⟩ := h.extend
  obtain ⟨t,ht',ha,hb⟩ := (hm 0).1
  have hr : U < t := by linarith
  have hp := hu.trans hr
  let J := shared U l f D Y X
  have hcov : Y ⊆ (Y ∩ X) ∪ F '' (J ∪ missing U D) := by
    intro y hY
    by_cases he : y ∈ X
    · exact .inl ⟨hY,he⟩
    have hg : Continuous (fun u => σ*(F u-f l)) :=
      continuous_const.mul (hF.sub continuous_const)
    obtain ⟨s,hs',hss⟩ := intermediate_value_Ioo hp.le hg.continuousOn
      (show σ*(y-f l) ∈ Ioo (σ*(F 0-f l)) (σ*(F t-f l)) from
        ⟨by simpa only [h₀,sub_self,mul_zero] using (ht _ hY).1,
          (ht _ hY).2.trans_lt (hr.trans_le (hs _ ht' hp))⟩)
    have heq : F s = y := by
      change σ*(F s-f l) = _ at hss
      rcases h.chart.1 with rfl|rfl <;> linarith
    have hsi : s ∈ Ioo (0:ℝ) (2*U) := ⟨hs'.1,hs'.2.trans hb⟩
    refine .inr ⟨s,?_,heq⟩
    by_cases hq : ∀ j, s ∈ D j
    · have ht := (hv _ (hq 0)).symm.trans heq
      exact .inl ⟨hsi,hq,ht.symm ▸ hY,ht.symm ▸ he⟩
    push Not at hq
    obtain ⟨j,hj⟩ := hq
    exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hsi,hj⟩)
  by_contra! hh
  have hb := (Section.length_upper hK (S := J) (f := F) (by
    intro x hx y hy
    have hx' := hx.2.1 0
    have hy' := hy.2.1 0
    rw [hv x hx',hv y hy']
    exact hk _ hx' hx.2.2.1 _ hy' hy.2.2.1)).trans (mul_le_mul_right hh.le _)
  have hf := (Section.length_upper (by norm_num : (0:ℝ) ≤ 6)
    (S := missing U D) (f := F) fun x _ y _ => hL x y).trans
      (mul_le_mul_right (miss hd hu hm) _)
  rw [image_union] at hcov
  have hh' := (hy.trans (measure_mono hcov)).trans
    ((measure_union_le _ _).trans (add_le_add hx ((measure_union_le _ _).trans
      (add_le_add hb hf))))
  rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh'
  exact hz.not_ge hh'

theorem shared_size {r K Z : ℝ} (h : Scale.Supply A σ l E (D 0) f)
    (hd : 0 < d) (hu : 0 < U) (hm : ∀ j, Abundant (D j) q d (2*U))
    (ht : ∀ y ∈ Y, σ*(y-f l) ∈ Ioc 0 U)
    (hy : ENNReal.ofReal Z ≤ volume Y)
    (hx : volume (Y ∩ X) ≤ ENNReal.ofReal (10752*d*U))
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hz : 10752*d*U+(K*r+6*(d*U)) < Z)
    (hk : ∀ x ∈ E, f x ∈ Y → ∀ y ∈ E, f y ∈ Y → |f x-f y| ≤ K*|x-y|) :
    ENNReal.ofReal r ≤ volume (shared U l f D Y X) := by
  refine shared_steps h hd hu hm ht hy hx hr hK hz ?_
  intro x ha h₁ y hb h₂
  simpa only [add_sub_add_left_eq_sub] using hk _ (h.allowed _ ha) h₁ _ (h.allowed _ hb) h₂

/-- Positive room for a common amplitude. The chart need not fill
an interval, and the allowed steps may be chosen independently. -/
theorem common (h : Scale.Supply A σ l E (D 0) f)
    (hd : 0 < d) (hu : 0 < U) (hm : ∀ j, Abundant (D j) q d (2*U))
    (ht : ∀ y ∈ Y, σ*(y-f l) ∈ Ioc 0 U)
    (hy : ENNReal.ofReal (32768*d*U) ≤ volume Y)
    (hx : volume (Y ∩ X) ≤ ENNReal.ofReal (10752*d*U)) :
    ENNReal.ofReal (d*U) ≤ volume (shared U l f D Y X) := by
  refine shared_size h hd hu hm ht hy hx (by positivity) (by norm_num : (0:ℝ) ≤ 6)
    (by linarith only [mul_pos hd hu]) ?_
  exact fun _ hx _ _ hy _ => (h.chart.bounds hy hx).2

end
end Tidal.Cluster
