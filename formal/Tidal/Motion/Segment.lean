import Tidal.Motion.Compare

open Set Filter Topology Real
namespace Tidal.Motion
noncomputable section
open Tidal.Frame Particle Vacuum
open scoped Classical

variable {g : Weaver.Metric} {T ξ η θ τ S X Y Z σ : ℝ → ℝ} {v w : ℝ → Velocity}
  {E L : ℝ}

-- The time change lets us apply the half-line uniqueness theorem
-- to an open-ended segment without assuming a continuation.
private theorem ray (h : ∀ t ∈ Icc 0 E, FallAt g T ξ η θ τ v t) (hp : 0 < E) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ Ico 0 E ⊆ z '' Ici 0 ∧
      Fall g (T ∘ z) (ξ ∘ z) (η ∘ z) (θ ∘ z) (τ ∘ z) (v ∘ z) := by
  let z t := E-E*exp (-t)
  refine ⟨z,by simp [z],?_,?_⟩
  · intro t ht
    have hx := sub_pos.mpr ht.2
    refine ⟨-log ((E-t)/E),neg_nonneg.mpr (log_nonpos (by positivity)
      ((div_le_one hp).mpr (sub_le_self _ ht.1))),?_⟩
    dsimp only [z]
    rw [neg_neg,exp_log (by positivity),mul_div_cancel₀ _ hp.ne',sub_sub_cancel]
  intro s hs
  let l := E*exp (-s)
  have hl : 0 < l := mul_pos hp (exp_pos _)
  have hz : z s ∈ Icc 0 E := ⟨sub_nonneg.mpr
    (mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr (neg_nonpos.mpr hs))),sub_le_self _ hl.le⟩
  have hd : HasDerivAt z l s := by
    simpa only [mul_neg_one,neg_neg,mul_neg,mul_one,Pi.neg_apply] using
      ((((hasDerivAt_id' s).neg.exp).const_mul E).const_sub E)
  obtain ⟨hu,d,r,hr,ho,hT,hξ,hη,hθ,hτ,he,hv⟩ := h _ hz
  refine ⟨hu,⟨d.o*l,d.x*l,d.y*l,d.b*l⟩,r*l,mul_pos hr hl,mul_pos ho hl,
    hT.comp _ hd,hξ.comp _ hd,hη.comp _ hd,hθ.comp _ hd,hτ.comp _ hd,?_,?_⟩
  · intro i
    have hi := he i
    cases i <;> simp only [eval,Function.comp_apply] at hi ⊢ <;> linear_combination l*hi
  intro i
  convert! (hv i).comp s hd using 1
  simp only [Function.comp_apply]
  ring

/-- Compare two finite flights without assuming either extends to zero area. -/
theorem segment (hg : Weaver.Cylinder g)
    (h : ∀ t ∈ Icc 0 E, FallAt g T ξ η θ τ v t) (hs : StrictMonoOn T (Icc 0 E))
    (k : ∀ t ∈ Icc 0 L, FallAt g S X Y Z σ w t)
    (hT : T 0 = S 0) (hx : ξ 0 = X 0) (hy : η 0 = Y 0) (hz : θ 0 = Z 0)
    (hv : v 0 = w 0) (hl : 0 < L) (he : T E ≤ S L) :
    ∀ t ∈ Ico 0 E, ∃ u ∈ Ico 0 L,
      T t = S u ∧ θ t = Z u ∧ τ t-τ 0 = σ u-σ 0 ∧ v t = w u := by
  intro t ht
  have hp := ht.1.trans_lt ht.2
  have hu : T t < S L :=
    (hs (Ico_subset_Icc_self ht) (right_mem_Icc.mpr hp.le) ht.2).trans_le he
  have hc : ContinuousOn S (Icc 0 L) := by
    intro t ht
    obtain ⟨_,_,_,_,_,hd,_⟩ := k _ ht
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨u,hw,hd⟩ := intermediate_value_Icc hl.le hc
    (show T t ∈ Icc (S 0) (S L) from ⟨hT.ge.trans (hs.monotoneOn
      (left_mem_Icc.mpr hp.le) (Ico_subset_Icc_self ht) ht.1),hu.le⟩)
  have hu' : u ∈ Ico 0 L := ⟨hw.1,hw.2.lt_of_ne fun e => hu.ne (hd.symm.trans (congrArg S e))⟩
  refine ⟨u,hu',hd.symm,?_⟩
  obtain ⟨r,hr,hh,ha⟩ := ray h hp
  obtain ⟨s,hs,hk,hb⟩ := ray k hl
  obtain ⟨a,ha',rfl⟩ := hh ht
  obtain ⟨b,hb',rfl⟩ := hk hu'
  have eq := unique hg ha hb
    (by rw [Function.comp_apply,Function.comp_apply,hr,hs,hT])
    (by rw [Function.comp_apply,Function.comp_apply,hr,hs,hx])
    (by rw [Function.comp_apply,Function.comp_apply,hr,hs,hy])
    (by rw [Function.comp_apply,Function.comp_apply,hr,hs,hz])
    (by rw [Function.comp_apply,Function.comp_apply,hr,hs,hv])
    ha' hb' hd.symm
  simpa only [Function.comp_apply,hr,hs] using eq.2.2

end
end Tidal.Motion
